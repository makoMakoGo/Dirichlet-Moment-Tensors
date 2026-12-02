#!/usr/bin/env python3
"""Reproducible checks for the Dirichlet moment tensor preprint.
Python 3; numpy, scipy, sympy, mpmath, matplotlib. No random data or external files.
Evaluate the multinomial expansion directly, without using the Gamma derivative identity.
"""
import argparse
from pathlib import Path
from math import factorial, comb
from itertools import combinations
import csv
import numpy as np
import sympy as sp
from scipy.special import poch
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

PROJECT_ROOT = Path(__file__).resolve().parents[1]


def comps(m, n):
    if n == 1:
        yield (m,)
    else:
        for i in range(m + 1):
            for tail in comps(m - i, n - 1):
                yield (i,) + tail


def tangent_basis(r, z):
    """Deterministic orthonormal basis for span{r, z}^perp via column-pivoted Gram-Schmidt."""
    n = len(r)
    # Since ||r||_2 = ||z||_2 = 1 and r^T z = 0 on M_p, project canonical basis onto {r, z}^perp.
    P = np.eye(n) - np.outer(r, r) - np.outer(z, z)
    cols = []
    used = np.zeros(n, dtype=bool)
    work = P.copy()
    for _ in range(n - 2):
        norms = np.linalg.norm(work, axis=0)
        norms[used] = -1.0
        j = int(np.argmax(norms))
        used[j] = True
        q = work[:, j].copy()
        # Re-orthogonalize against r, z and previously selected basis vectors for full precision.
        for b in [r, z, *cols]:
            q -= np.dot(b, q) * b
        q /= np.linalg.norm(q)
        cols.append(q)
        work -= np.outer(q, q @ work)
    Z = np.column_stack(cols)
    return Z


class Moment:
    def __init__(self, alpha, m):
        self.alpha = np.array(alpha, float)
        self.A = self.alpha.sum()
        self.p = self.alpha / self.A
        self.n = n = len(alpha)
        self.m = m
        self.k = k = np.array(list(comps(m, n)))
        coef = factorial(m) * (self.A + 1) ** (m / 2) / poch(self.A, m)
        fact = np.array([factorial(j) for j in range(m + 1)], float)
        self.c = coef * np.prod(poch(self.alpha[None, :], k), axis=1) / np.prod(fact[k], axis=1)
        self.grad = [self.derivative([i]) for i in range(n)]
        self.hess = [[self.derivative([i, j]) for j in range(n)] for i in range(n)]

    def derivative(self, inds):
        k = self.k.copy()
        c = self.c.copy()
        for i in inds:
            c *= k[:, i]
            k[:, i] -= 1
        good = c != 0
        return k[good], c[good]

    @staticmethod
    def eval_poly(t, k, c):
        return c @ np.prod(t[None, :] ** k, axis=1)

    def value(self, t):
        return self.eval_poly(t, self.k, self.c)

    def eval(self, t):
        f = self.value(t)
        g = np.array([self.eval_poly(t, *d) for d in self.grad])
        H = np.array([[self.eval_poly(t, *d) for d in row] for row in self.hess])
        r = np.sqrt(self.p)
        z = r * t
        Z = tangent_basis(r, z)
        gw = g / r
        Hs = Z.T @ (H / np.outer(r, r) - self.m * f * np.eye(self.n)) @ Z
        ev = np.linalg.eigvalsh(Hs)
        res = np.linalg.norm(Z.T @ gw) / max(1.0, np.linalg.norm(gw))
        return f, res, ev


def two_level(p, S):
    mask = np.zeros(len(p), bool)
    mask[list(S)] = True
    P = p[mask].sum()
    return np.where(mask, np.sqrt((1 - P) / P), -np.sqrt(P / (1 - P)))


def beta_eigenvalue(alpha, m, P):
    # Higher precision to avoid cancellation in central moments.
    import mpmath as mp
    with mp.workdps(60):
        A = mp.mpf(str(sum(alpha)))
        P = mp.mpf(str(P))
        s = sum(
            mp.binomial(m, j) * (-P) ** (m - j) * mp.rf(A * P, j) / mp.rf(A, j)
            for j in range(m + 1)
        )
        return float(((A + 1) / (P * (1 - P))) ** (mp.mpf(m) / 2) * s)


def partitions(n, k):
    """Unlabelled partitions, via restricted-growth strings."""
    def rec(labels, used):
        if len(labels) == n:
            if used == k:
                yield [np.where(np.array(labels) == i)[0] for i in range(k)]
            return
        for j in range(min(used + 1, k)):
            yield from rec(labels + [j], max(used, j + 1))

    yield from rec([0], 1)


def inertia(ev):
    tol = 1e-8 * max(1, np.max(np.abs(ev)))
    return int(sum(ev > tol)), int(sum(ev < -tol)), int(sum(abs(ev) <= tol))


def odd_checks():
    cases = [(1, 1, 1), (6, 3, 1), (0.7, 1.1, 2.2, 3.7), (0.13, 0.27, 0.49, 1.1, 2.3), (4, 3, 2, 1, 1)]
    rows = []
    for alpha in cases:
        for m in (3, 5, 7, 9):
            M = Moment(alpha, m)
            n = M.n
            p = M.p
            rmax = errmax = 0.0
            count = [0, 0, 0]
            for size in range(1, n):
                for S in combinations(range(n), size):
                    t = two_level(p, S)
                    f, r, ev = M.eval(t)
                    target = beta_eigenvalue(alpha, m, sum(p[i] for i in S))
                    rmax = max(rmax, r)
                    errmax = max(errmax, abs(f - target) / max(1, abs(target)))
                    expected = (size - 1, n - size - 1, 0)
                    assert inertia(ev) == expected, (alpha, m, S, ev, expected)
                    count[0 if size == 1 else 1 if size == n - 1 else 2] += 1
            assert rmax < 1e-9 and errmax < 1e-8
            rows.append([str(alpha), m, *count, rmax, errmax])
    return rows


def quartic_checks():
    cases = [(4, 4, 2), (1, 2, 4), (11, 17, 29, 43), (7, 12, 19, 25, 37), (1, 1, 1, 1), (1, 1, 1, 1, 1)]
    # No subset mass 1/3 in the selected cases.
    rows = []
    for alpha in cases:
        M = Moment(alpha, 4)
        p = M.p
        n = M.n
        assert all(
            abs(sum(p[i] for i in S) - 1 / 3) > 1e-10
            for j in range(1, n)
            for S in combinations(range(n), j)
        )
        counts = [0, 0, 0]
        rmax = 0.0
        for k in (2, 3):
            for blocks in partitions(n, k):
                w = np.array([p[B].sum() for B in blocks])
                t = np.empty(n)
                if k == 2:
                    t = two_level(p, blocks[0])
                    P = w[0]
                    d = [2 - 3 * P, 3 * P - 1]
                    pos = sum(len(B) - 1 for B, v in zip(blocks, d) if v > 0)
                    neg = n - 2 - pos
                else:
                    vals = np.array([w[1] - w[2], w[2] - w[0], w[0] - w[1]])
                    vals /= np.sqrt(w @ (vals * vals))
                    for B, v in zip(blocks, vals):
                        t[B] = v
                    order = np.argsort(vals)
                    mid = order[1]
                    pos = sum(len(blocks[i]) - 1 for i in (order[0], order[2])) + int(w[mid] > 1 / 3)
                    neg = n - 2 - pos
                f, r, ev = M.eval(t)
                rmax = max(rmax, r)
                assert inertia(ev) == (pos, neg, 0), (alpha, blocks, t, ev, pos, neg)
                counts[0 if pos == 0 else 1 if neg == 0 else 2] += 1
        k = int(sum(p > 1 / 3))
        assert counts[0] == n - k + comb(k, 2)
        assert sum(counts) == (3 ** (n - 1) - 1) // 2 and rmax < 1e-9
        rows.append([str(alpha), *counts, rmax])
    return rows


def sixth_checks():
    p = np.array([0.38, 0.31, 0.31])
    t = two_level(p, [0])
    rows = []
    for A in (1.0, 3.0, 1180 / 589):
        alpha = A * p
        M = Moment(alpha, 6)
        f, r, ev = M.eval(t)
        # f_6 = factor * (J_6 + 15 A^2), so its Hessian is
        # the Hessian of J_6 multiplied by this positive factor.
        factor = A * (A + 1) ** 3 / poch(A, 6)
        D6 = 21240000 / 346921 - 18000 / 589 * A
        assert np.allclose(ev, factor * D6, rtol=1e-9, atol=1e-10), (A, ev, factor * D6)
        rows.append((A, float(ev[0]), float(factor * D6), r))
    return rows


def degenerate_quartic_check():
    M = Moment((1, 1, 1), 4)
    a = np.array([1.0, -1.0, 0.0]) * np.sqrt(1.5)
    b = np.array([1.0, 1.0, -2.0]) / np.sqrt(2)
    values = []
    for theta in np.linspace(0, 2 * np.pi, 64, endpoint=False):
        t = a * np.cos(theta) + b * np.sin(theta)
        f, r, ev = M.eval(t)
        assert r < 1e-12 and np.max(abs(ev)) < 1e-10
        values.append(f)
    assert np.ptp(values) < 1e-12
    return values[0]


def counterexample():
    # 1. Exact rational check of fifth-moment counterexample at alpha = 1, n = 5.
    u = sp.Matrix([2, -1, -1, 0, 0]) / sp.sqrt(6)
    v = sp.Matrix([4, -1, -1, -1, -1]) / sp.sqrt(20)

    def exact5(t):
        return sp.simplify(
            sum(sp.prod(t[i] ** k[i] for i in range(5)) for k in comps(5, 5))
            * sp.factorial(5)
            / sp.rf(5, 5)
        )

    r = [sp.simplify(exact5(t) / sum(x ** 5 for x in t)) for t in (u, v)]
    assert r == [sp.Rational(1, 315), sp.Rational(101, 32130)]

    # 2. Symbolic verification of the Newton symmetric-polynomial identities for M_5 and M_6.
    alpha_sym = sp.Symbol('alpha', positive=True)
    e3, e4, e5, e6 = sp.symbols('e3 e4 e5 e6')
    e_seq = [sp.Integer(1), sp.Integer(0), -sp.Rational(1, 2), e3, e4, e5, e6]
    s_seq = [sp.Symbol('n'), sp.Integer(0)]
    for k in range(2, 7):
        rhs = k * e_seq[k] - sum((-1) ** (i - 1) * e_seq[k - i] * s_seq[i] for i in range(1, k))
        s_seq.append(sp.expand((-1) ** (k - 1) * rhs))
    M5_id = sp.expand(24 * alpha_sym * s_seq[5] + 20 * alpha_sym ** 2 * s_seq[3])
    M6_id = sp.expand(
        120 * alpha_sym * s_seq[6]
        + 90 * alpha_sym ** 2 * s_seq[4]
        + 40 * alpha_sym ** 2 * s_seq[3] ** 2
        + 15 * alpha_sym ** 3
    )
    assert sp.expand(M5_id - (24 * alpha_sym * (alpha_sym + 1) * s_seq[5] - 120 * alpha_sym ** 2 * e5)) == 0
    assert sp.expand(
        M6_id - (120 * alpha_sym * (alpha_sym + 1) * s_seq[6] + 720 * alpha_sym ** 2 * e6 + 15 * alpha_sym ** 2 * (alpha_sym + 1))
    ) == 0
    return r


def plots(output_dir):
    # Exact population objectives, evaluated by the independent multinomial formula.
    p = np.array([0.4, 0.4, 0.2])
    alpha = 10 * p
    x = np.array([0.5, 0.5, -2.0])
    y = np.array([np.sqrt(1.25), -np.sqrt(1.25), 0.0])
    theta = np.linspace(0, 2 * np.pi, 1601)
    ts = np.cos(theta)[:, None] * x + np.sin(theta)[:, None] * y

    fig, axes = plt.subplots(2, 1, figsize=(7.2, 5.4), sharex=True, constrained_layout=True)
    colors = ['#1f4d7a', '#b36b29', '#34776b']
    for m, col in zip((3, 5, 7), colors):
        M = Moment(alpha, m)
        f = np.array([M.value(t) for t in ts])
        f /= np.max(np.abs(f))
        axes[0].plot(theta, f, label=f'$m={m}$', color=col, lw=1.6)

    M4 = Moment(alpha, 4)
    f4 = np.array([M4.value(t) for t in ts])
    axes[1].plot(theta, f4, color='#1f4d7a', lw=1.8, label='Fourth moment')

    vertex_angles = []
    for i in range(3):
        t = two_level(p, [i])
        th = np.arctan2(p @ (t * y), p @ (t * x)) % (2 * np.pi)
        for a in (th, (th + np.pi) % (2 * np.pi)):
            vertex_angles.append((i, a))
            for ax in axes:
                ax.axvline(a, color='#707070', lw=0.75, ls='--', alpha=0.8)

    # Mark vertex minima near pi/2 and 3*pi/2 on the fourth-moment curve as open circles,
    # and the nonvertex strict local maxima at pi/2 and 3*pi/2 as filled orange circles.
    min_angles = [a for i, a in vertex_angles if i in (0, 1)]
    for idx_a, a in enumerate(min_angles):
        val_min = M4.value(np.cos(a) * x + np.sin(a) * y)
        axes[1].plot(
            a, val_min, 'o', mfc='white', mec='#555555', mew=1.1, ms=4.2, zorder=4,
            label='Vertex minima ($p_1,p_2>1/3$)' if idx_a == 0 else None,
        )

    for idx_a, a in enumerate((np.pi / 2, 3 * np.pi / 2)):
        val_max = M4.value(np.cos(a) * x + np.sin(a) * y)
        axes[1].axvline(a, color='#b36b29', lw=1.0, ls=':', alpha=0.95)
        axes[1].plot(
            a, val_max, 'o', color='#b36b29', ms=4.5, zorder=5,
            label='Nonvertex maximum' if idx_a == 0 else None,
        )

    # Zoomed inset centered in the left valley above theta = pi/2 (zero curve/label overlap).
    ax_ins = axes[1].inset_axes([0.152, 0.44, 0.23, 0.44])
    th_lo, th_hi = 0.28 * np.pi, 0.72 * np.pi
    mask_ins = (theta >= th_lo) & (theta <= th_hi)
    ax_ins.plot(theta[mask_ins], f4[mask_ins], color='#1f4d7a', lw=1.5)
    for a in min_angles:
        if th_lo <= a <= th_hi:
            ax_ins.axvline(a, color='#707070', lw=0.7, ls='--', alpha=0.8)
            ax_ins.plot(a, M4.value(np.cos(a) * x + np.sin(a) * y), 'o', mfc='white', mec='#555555', mew=1.1, ms=4.2, zorder=4)
    ax_ins.axvline(np.pi / 2, color='#b36b29', lw=0.95, ls=':')
    ax_ins.plot(np.pi / 2, M4.value(y), 'o', color='#b36b29', ms=4.5, zorder=5)
    ax_ins.set_xlim(th_lo, th_hi)
    ax_ins.set_ylim(2.600, 2.654)
    ax_ins.set_xticks([min(a for a in min_angles if th_lo <= a <= th_hi), np.pi / 2, max(a for a in min_angles if th_lo <= a <= th_hi)])
    ax_ins.set_xticklabels(['', r'$\pi/2$', ''], fontsize=7.5)
    ax_ins.set_yticks([2.61, 2.64])
    ax_ins.tick_params(labelsize=7.5, length=2.5)
    ax_ins.set_title(r'Zoom near $\theta=\pi/2$', fontsize=8, pad=2.5)
    ax_ins.grid(axis='y', alpha=0.18)
    axes[1].indicate_inset_zoom(ax_ins, edgecolor='#888888', alpha=0.65, lw=0.7)

    axes[0].legend(
        frameon=True, facecolor='white', edgecolor='none', framealpha=0.88,
        ncol=3, loc='upper center', bbox_to_anchor=(0.75, 0.99), fontsize=8.8,
    )
    axes[1].legend(
        frameon=True, facecolor='white', edgecolor='none', framealpha=0.88,
        loc='upper center', bbox_to_anchor=(0.75, 0.95), fontsize=8.0,
    )
    axes[0].set_ylabel('Rescaled moment')
    axes[1].set_ylabel('Fourth moment')
    axes[1].set_xlabel(r'Angle $\theta$ (radians)')
    axes[0].set_title('Odd orders share the six vertex critical points', loc='left', fontsize=10)
    axes[1].set_title('Fourth order splits heavy-vertex extrema and adds a nonvertex maximum', loc='left', fontsize=10)
    axes[1].set_xticks(np.arange(5) * np.pi / 2, ['0', r'$\pi/2$', r'$\pi$', r'$3\pi/2$', r'$2\pi$'])
    for ax in axes:
        ax.spines[['top', 'right']].set_visible(False)
        ax.set_xlim(0, 2 * np.pi)
        ax.grid(axis='y', alpha=0.15)
    fig.savefig(output_dir / 'landscapes.pdf', bbox_inches='tight')
    plt.close(fig)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '--output-dir',
        type=Path,
        default=PROJECT_ROOT / 'build' / 'verification',
        help='Directory for the generated CSV files and PDF figure.',
    )
    output_dir = parser.parse_args().output_dir
    output_dir.mkdir(parents=True, exist_ok=True)

    r = counterexample()
    print('Exact fifth-moment ratios:', r)
    odd = odd_checks()
    fourth = quartic_checks()
    sixth = sixth_checks()
    flat = degenerate_quartic_check()
    plots(output_dir)
    with (output_dir / 'odd_checks.csv').open('w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['alpha', 'order', 'maxima', 'minima', 'saddles', 'relative_gradient_residual', 'relative_beta_value_error'])
        w.writerows(odd)
    with (output_dir / 'quartic_checks.csv').open('w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['alpha', 'maxima_lines', 'minima_lines', 'saddle_lines', 'relative_gradient_residual'])
        w.writerows(fourth)
    with (output_dir / 'sixth_checks.csv').open('w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['concentration', 'direct_hessian', 'analytic_hessian', 'relative_gradient_residual'])
        w.writerows(sixth)
    print('Sixth-order transition:', sixth)
    print('Uniform three-coordinate fourth-moment circle:', flat)
    print('Odd checks:', len(odd), 'configurations,', sum(sum(x[2:5]) for x in odd), 'oriented critical points')
    print('Max odd residual:', max(x[-2] for x in odd), 'max scaled eigenvalue error:', max(x[-1] for x in odd))
    for alpha_str in dict.fromkeys(x[0] for x in odd):
        sub = [x for x in odd if x[0] == alpha_str]
        print('  Odd group', alpha_str, 'max res =', max(x[-2] for x in sub), 'max beta err =', max(x[-1] for x in sub))
    print('Quartic checks:', len(fourth), 'configurations,', sum(sum(x[1:4]) for x in fourth), 'critical lines')
    for row in fourth:
        print(' ', row)
