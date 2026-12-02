#!/usr/bin/env python3
"""Generate publication-grade README illustrations for Dirichlet Moment Tensors.

Outputs (saved to assets/):
  1. 3d_spherical_landscapes.png : 3-panel 3D landscapes on S^2 (n = 4 whitened simplex)
                                   comparing m = 3 (odd), m = 4 (even bifurcation), m = 5 (odd invariance).
  2. phase_diagrams.png          : 3-panel exact 2D geometric & phase atlas:
                                   (a) m = 4 maxima phase diagram on the n = 4 slice p_3 = p_4,
                                   (b) 1D weighted-circle landscape comparison (m = 3, 5 vs m = 4),
                                   (c) m = 6 singleton curvature phase diagram D_6(P, A) = 0.
"""
from itertools import combinations
from math import factorial
from pathlib import Path
import numpy as np
from scipy.special import poch
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from matplotlib.lines import Line2D


PROJECT_ROOT = Path(__file__).resolve().parents[1]
ASSETS_DIR = PROJECT_ROOT / "assets"


def comps(m: int, n: int):
    if n == 1:
        yield (m,)
    else:
        for i in range(m + 1):
            for tail in comps(m - i, n - 1):
                yield (i,) + tail


def build_whitened_basis(p: np.ndarray) -> np.ndarray:
    """Construct d x n matrix B with B p = 0, B diag(p) B^T = I_d, d = n - 1."""
    n = len(p)
    r = np.sqrt(p)
    P_orth = np.eye(n) - np.outer(r, r)
    cols = []
    for j in range(n):
        q = P_orth[:, j].copy()
        for b in cols:
            q -= np.dot(b, q) * b
        nrm = np.linalg.norm(q)
        if nrm > 1e-10:
            cols.append(q / nrm)
        if len(cols) == n - 1:
            break
    Q = np.vstack(cols)
    return Q / r[None, :]


def eval_moment_grid(alpha: np.ndarray, m: int, B: np.ndarray, V: np.ndarray) -> np.ndarray:
    """Evaluate exact population central moment f_m(v) = E[(v^T X)^m] on array V (..., d)."""
    A = float(np.sum(alpha))
    n = len(alpha)
    ks = np.array(list(comps(m, n)), dtype=int)
    coef = factorial(m) * (A + 1.0) ** (m / 2.0) / poch(A, m)
    fact = np.array([factorial(j) for j in range(m + 1)], dtype=float)
    weights = coef * np.prod(poch(alpha[None, :], ks), axis=1) / np.prod(fact[ks], axis=1)

    T = V @ B
    orig_shape = T.shape[:-1]
    T_flat = T.reshape(-1, n)
    vals = np.zeros(T_flat.shape[0], dtype=float)
    for w_r, k_r in zip(weights, ks):
        term = np.ones(T_flat.shape[0], dtype=float)
        for i in range(n):
            if k_r[i] > 0:
                term *= T_flat[:, i] ** k_r[i]
        vals += w_r * term
    return vals.reshape(orig_shape)


def two_level_vec(p: np.ndarray, S) -> np.ndarray:
    mask = np.zeros(len(p), dtype=bool)
    mask[list(S)] = True
    P = float(p[mask].sum())
    return np.where(mask, np.sqrt((1.0 - P) / P), -np.sqrt(P / (1.0 - P)))


def make_figure_3d_spheres():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "mathtext.fontset": "cm",
    })
    alpha = np.array([4.0, 4.0, 1.5, 1.5])  # A = 11, p = (4/11, 4/11, 1.5/11, 1.5/11), k = 2 (> 1/3)
    p = alpha / alpha.sum()
    B = build_whitened_basis(p)

    # Orient basis relative to -v_{3} so v_{3} sits at the back pole (-x) while all three
    # other vertices v_{0}, v_{1}, v_{2}, the antipodal minimum v_{0,1,2} = -v_{3}, and the
    # nonvertex 3-level maximum +v_nv lie squarely on the visible front hemisphere.
    e_x = -(B @ (p * two_level_vec(p, [3])))
    e_x /= np.linalg.norm(e_x)
    e_y = B @ (p * np.array([1.0, -1.0, 0.0, 0.0]))
    e_y -= np.dot(e_y, e_x) * e_x
    e_y /= np.linalg.norm(e_y)
    e_z = np.cross(e_x, e_y)
    R_rot = np.vstack([e_x, e_y, e_z])
    B = R_rot @ B

    elev_deg, azim_deg = 16.0, 18.0
    el_r, az_r = np.deg2rad(elev_deg), np.deg2rad(azim_deg)
    cam_dir = np.array([
        np.cos(el_r) * np.cos(az_r),
        np.cos(el_r) * np.sin(az_r),
        np.sin(el_r),
    ])

    # High-resolution spherical mesh on S^2
    n_u, n_v = 120, 240
    theta = np.linspace(0, np.pi, n_u)
    phi = np.linspace(0, 2 * np.pi, n_v)
    TH, PH = np.meshgrid(theta, phi, indexing="ij")
    VX = np.sin(TH) * np.cos(PH)
    VY = np.sin(TH) * np.sin(PH)
    VZ = np.cos(TH)
    V_grid = np.stack([VX, VY, VZ], axis=-1)

    fig = plt.figure(figsize=(15.4, 5.25), dpi=300, facecolor="white")
    gs = fig.add_gridspec(1, 3, wspace=0.02, left=0.01, right=0.99, top=0.84, bottom=0.14)

    orders = [
        (3, r"(a) Odd Order $m = 3$: Universal Morse Landscape",
         r"$14$ critical points: $4$ vertex max, $6$ saddles, $4$ antipodal min"),
        (4, r"(b) Even Order $m = 4$: Heavy-Vertex Bifurcation",
         r"Heavy vertices $p_1, p_2 > \frac{1}{3}$ invert to min; nonvertex 3-level max emerges"),
        (5, r"(c) Odd Order $m = 5$: Exact Critical-Set Invariance",
         r"Cross-moments enter $f_5$, yet all $14$ critical points & indices match $m = 3$"),
    ]

    cmap = plt.cm.RdYlBu_r

    for idx, (m, title, subtitle) in enumerate(orders):
        ax = fig.add_subplot(gs[0, idx], projection="3d", facecolor="white")
        ax.computed_zorder = False  # Respect explicit zorder so front-hemisphere markers are never occluded

        F = eval_moment_grid(alpha, m, B, V_grid)
        f_min, f_max = float(F.min()), float(F.max())
        F_lin = np.clip((F - f_min) / (f_max - f_min + 1e-15), 0.0, 1.0)
        # Concave contrast compression at m=4 makes the heavy-vertex bifurcation ridge visually distinct alongside light-vertex peaks
        F_vis = F_lin ** 0.45 if m == 4 else F_lin

        R_surf = 1.0 + 0.20 * (F_vis - 0.5)
        SX, SY, SZ = R_surf * VX, R_surf * VY, R_surf * VZ

        facecolors = cmap(F_vis)
        ax.plot_surface(
            SX, SY, SZ,
            facecolors=facecolors,
            rstride=1, cstride=1,
            linewidth=0, antialiased=True, shade=True, alpha=0.96,
            zorder=1,
        )

        def front_lift(unit_vecs):
            """Keep front-hemisphere critical directions and lift slightly off the radial surface."""
            kept = []
            for v_u in unit_vecs:
                v_u = v_u / np.linalg.norm(v_u)
                if float(np.dot(v_u, cam_dir)) >= 0.05:
                    val = float(eval_moment_grid(alpha, m, B, v_u[None, :])[0])
                    vn = float(np.clip((val - f_min) / (f_max - f_min + 1e-15), 0.0, 1.0))
                    vv = vn ** 0.45 if m == 4 else vn
                    kept.append((1.0 + 0.20 * (vv - 0.5) + 0.04) * v_u)
            return np.array(kept) if kept else np.empty((0, 3))

        if m in (3, 5):
            max_u = [B @ (p * two_level_vec(p, [i])) for i in range(4)]
            min_u = [B @ (p * two_level_vec(p, S)) for S in combinations(range(4), 3)]
            sad_u = [B @ (p * two_level_vec(p, S)) for S in combinations(range(4), 2)]

            pts_max = front_lift(max_u)
            pts_min = front_lift(min_u)
            pts_sad = front_lift(sad_u)

            if len(pts_max):
                ax.scatter(
                    pts_max[:, 0], pts_max[:, 1], pts_max[:, 2],
                    s=125, marker="*", c="#FFD700", edgecolors="#111111",
                    linewidths=1.0, depthshade=False, zorder=12,
                )
            if len(pts_sad):
                ax.scatter(
                    pts_sad[:, 0], pts_sad[:, 1], pts_sad[:, 2],
                    s=46, marker="D", c="#2EC4B6", edgecolors="#111111",
                    linewidths=0.8, depthshade=False, zorder=11,
                )
            if len(pts_min):
                ax.scatter(
                    pts_min[:, 0], pts_min[:, 1], pts_min[:, 2],
                    s=50, marker="o", c="#1B365D", edgecolors="white",
                    linewidths=0.95, depthshade=False, zorder=10,
                )
        else:
            # m = 4:
            # - Light vertex lines {2}, {3}: strict local maxima
            light_u = [sgn * (B @ (p * two_level_vec(p, [i]))) for i in (2, 3) for sgn in (1.0, -1.0)]
            # - Nonvertex 3-level line ({0}, {2,3}, {1}): strict local maximum!
            t_nv = np.array([1.0, -1.0, 0.0, 0.0]) / np.sqrt(p[0] + p[1])
            nv_u = [B @ (p * t_nv), -B @ (p * t_nv)]
            # - Heavy vertex lines {0}, {1}: flipped to strict local minima!
            heavy_u = [sgn * (B @ (p * two_level_vec(p, [i]))) for i in (0, 1) for sgn in (1.0, -1.0)]
            # - Two-element saddles (e.g. {0, 1}, {0, 2}, {1, 2}, ...)
            sad4_u = [B @ (p * two_level_vec(p, S)) for S in combinations(range(4), 2)]

            pts_lmax = front_lift(light_u)
            pts_nv = front_lift(nv_u)
            pts_hmin = front_lift(heavy_u)
            pts_sad4 = front_lift(sad4_u)

            if len(pts_lmax):
                ax.scatter(
                    pts_lmax[:, 0], pts_lmax[:, 1], pts_lmax[:, 2],
                    s=125, marker="*", c="#FFD700", edgecolors="#111111",
                    linewidths=1.0, depthshade=False, zorder=12,
                )
            if len(pts_nv):
                ax.scatter(
                    pts_nv[:, 0], pts_nv[:, 1], pts_nv[:, 2],
                    s=155, marker="*", c="#FF3B30", edgecolors="#111111",
                    linewidths=1.1, depthshade=False, zorder=13,
                )
            if len(pts_sad4):
                ax.scatter(
                    pts_sad4[:, 0], pts_sad4[:, 1], pts_sad4[:, 2],
                    s=44, marker="D", c="#2EC4B6", edgecolors="#111111",
                    linewidths=0.8, depthshade=False, zorder=11,
                )
            if len(pts_hmin):
                ax.scatter(
                    pts_hmin[:, 0], pts_hmin[:, 1], pts_hmin[:, 2],
                    s=58, marker="o", c="#1B365D", edgecolors="white",
                    linewidths=1.0, depthshade=False, zorder=12,
                )

        ax.view_init(elev=elev_deg, azim=azim_deg)
        lim = 0.84
        ax.set_xlim(-lim, lim)
        ax.set_ylim(-lim, lim)
        ax.set_zlim(-lim, lim)
        ax.set_box_aspect((1, 1, 1))
        ax.set_axis_off()
        ax.set_title(title, fontsize=11.3, fontweight="bold", pad=2, color="#0F172A")
        ax.text2D(
            0.5, 0.01, subtitle, transform=ax.transAxes,
            ha="center", va="top", fontsize=9.1, color="#334155",
        )

    fig.suptitle(
        r"Spherical Moment Landscapes $f_m(v) = \mathbb{E}[(v^\top X)^m]$ on $S^2$ ($n = 4,\ \alpha = (4, 4, 1.5, 1.5)$)",
        fontsize=13.4, fontweight="bold", y=0.955, color="#0F172A",
    )

    legend_handles = [
        Line2D([0], [0], marker="*", color="w", label="Vertex Strict Local Maximum",
               markerfacecolor="#FFD700", markeredgecolor="#111111", markersize=12.5),
        Line2D([0], [0], marker="*", color="w", label=r"Nonvertex 3-Level Maximum ($m=4$)",
               markerfacecolor="#FF3B30", markeredgecolor="#111111", markersize=13),
        Line2D([0], [0], marker="D", color="w", label="Strict Saddle (front hemisphere)",
               markerfacecolor="#2EC4B6", markeredgecolor="#111111", markersize=7.5),
        Line2D([0], [0], marker="o", color="w", label="Strict Local Minimum",
               markerfacecolor="#1B365D", markeredgecolor="white", markersize=8.5),
    ]
    fig.legend(
        handles=legend_handles, loc="lower center", ncol=4,
        frameon=True, facecolor="#F8FAFC", edgecolor="#CBD5E1",
        fontsize=9.3, bbox_to_anchor=(0.5, 0.015),
    )

    ASSETS_DIR.mkdir(parents=True, exist_ok=True)
    out_path = ASSETS_DIR / "3d_spherical_landscapes.png"
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f"Saved {out_path}")


def make_figure_phase_diagrams():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "mathtext.fontset": "cm",
    })
    fig, axes = plt.subplots(1, 3, figsize=(15.8, 4.85), dpi=300, facecolor="white")
    fig.subplots_adjust(left=0.048, right=0.985, top=0.825, bottom=0.16, wspace=0.25)

    # ---------------------------------------------------------
    # Panel (a): Quartic Maxima Phase Diagram on n = 4 slice p_3 = p_4
    # ---------------------------------------------------------
    ax0 = axes[0]
    poly_k0 = Polygon(
        [(1/3, 0.0), (1/3, 1/3), (0.0, 1/3)],
        closed=True, facecolor="#DBEAFE", edgecolor="none", alpha=0.95,
    )
    poly_k2_bottom = Polygon(
        [(0.0, 0.0), (1/3, 0.0), (0.0, 1/3)],
        closed=True, facecolor="#FEE2E2", edgecolor="none", alpha=0.92,
    )
    poly_k1_right = Polygon(
        [(1/3, 0.0), (1.0, 0.0), (2/3, 1/3), (1/3, 1/3)],
        closed=True, facecolor="#FEF3C7", edgecolor="none", alpha=0.92,
    )
    poly_k1_top = Polygon(
        [(0.0, 1/3), (1/3, 1/3), (1/3, 2/3), (0.0, 1.0)],
        closed=True, facecolor="#FEF3C7", edgecolor="none", alpha=0.92,
    )
    poly_k2_mid = Polygon(
        [(1/3, 1/3), (2/3, 1/3), (1/3, 2/3)],
        closed=True, facecolor="#FECACA", edgecolor="none", alpha=0.96,
    )
    for patch in (poly_k0, poly_k2_bottom, poly_k1_right, poly_k1_top, poly_k2_mid):
        ax0.add_patch(patch)

    # Critical hyperplanes p_i = 1/3
    ax0.plot([1/3, 1/3], [0, 2/3], ls="--", lw=1.4, color="#1E293B")
    ax0.plot([0, 2/3], [1/3, 1/3], ls="--", lw=1.4, color="#1E293B")
    ax0.plot([1/3, 0], [0, 1/3], ls="--", lw=1.4, color="#1E293B")
    ax0.plot([0, 1, 0, 0], [0, 0, 1, 0], lw=1.6, color="#0F172A")

    # Region labels placed cleanly without arrow crossings
    ax0.text(0.175, 0.265, r"$k=0$" + "\n" + r"$N_{\max}=4$", fontsize=7.4,
             ha="center", va="center", color="#1E3A8A", fontweight="bold")
    ax0.text(0.55, 0.14, r"$k=1$" + "\n" + r"$N_{\max}=3$", fontsize=8.4,
             ha="center", va="center", color="#92400E", fontweight="bold")
    ax0.text(0.14, 0.55, r"$k=1$" + "\n" + r"$N_{\max}=3$", fontsize=8.4,
             ha="center", va="center", color="#92400E", fontweight="bold")
    ax0.text(0.415, 0.485, r"$k=2$" + "\n" + r"$N_{\max}=3^*$", fontsize=7.3,
             ha="center", va="center", color="#991B1B", fontweight="bold")
    ax0.text(0.105, 0.095, r"$k=2$" + "\n" + r"$N_{\max}=3^*$", fontsize=7.2,
             ha="center", va="center", color="#991B1B", fontweight="bold")

    # Markers + clean callouts in the empty upper-right region (p1 + p2 > 1)
    ax0.scatter([0.25], [0.25], s=46, c="#1D4ED8", edgecolors="white", linewidths=0.9, zorder=6)
    ax0.annotate(
        r"Uniform $(\frac{1}{4},\frac{1}{4},\frac{1}{4},\frac{1}{4})$" + "\n(4 vertex max)",
        xy=(0.25, 0.25), xytext=(0.50, 0.84), fontsize=7.7,
        arrowprops=dict(arrowstyle="->", lw=0.95, color="#1D4ED8", connectionstyle="arc3,rad=-0.16"),
        bbox=dict(boxstyle="round,pad=0.25", fc="#EFF6FF", ec="#93C5FD", lw=0.8),
        color="#1E3A8A", fontweight="bold", ha="left", va="center",
    )

    ax0.scatter([4/11], [4/11], s=78, marker="*", c="#FF3B30", edgecolors="#111111", linewidths=0.85, zorder=7)
    ax0.annotate(
        r"Fig. 1: $\alpha=(4,4,1.5,1.5)$" + "\n($3^*$: 2 vertex + 1 nonvertex)",
        xy=(4/11, 4/11), xytext=(0.52, 0.58), fontsize=7.6,
        arrowprops=dict(arrowstyle="->", lw=1.0, color="#991B1B", connectionstyle="arc3,rad=0.14"),
        bbox=dict(boxstyle="round,pad=0.25", fc="#FEF2F2", ec="#FCA5A5", lw=0.8),
        color="#991B1B", fontweight="bold", ha="left", va="center",
    )

    ax0.set_xlim(-0.03, 1.05)
    ax0.set_ylim(-0.03, 1.03)
    ax0.set_aspect("equal")
    ax0.set_xlabel(r"Weight $p_1$", fontsize=9.8)
    ax0.set_ylabel(r"Weight $p_2$  ($p_3 = p_4 = \frac{1 - p_1 - p_2}{2}$)", fontsize=9.5)
    ax0.set_title(r"(a) Quartic Maxima Phase Diagram ($n=4$)", fontsize=10.5, fontweight="bold", color="#0F172A")
    ax0.spines[["top", "right"]].set_visible(False)

    # ---------------------------------------------------------
    # Panel (b): 1D Circle Comparison for alpha = (4, 4, 2)
    # ---------------------------------------------------------
    ax1 = axes[1]
    th = np.linspace(0, 2 * np.pi, 600)
    e1 = np.array([0.5, 0.5, -2.0])
    e2 = np.array([np.sqrt(5.0) / 2.0, -np.sqrt(5.0) / 2.0, 0.0])
    T_circ = np.outer(np.cos(th), e1) + np.outer(np.sin(th), e2)
    p3 = np.array([0.4, 0.4, 0.2])
    A3 = 10.0
    mu3 = T_circ ** 3 @ p3
    mu4 = T_circ ** 4 @ p3
    mu5 = T_circ ** 5 @ p3
    M3 = 2 * A3 * mu3
    M5 = 24 * A3 * mu5 + 20 * (A3 ** 2) * mu3

    ax1.plot(th, M3 / np.max(np.abs(M3)), lw=2.1, color="#2563EB", label=r"$m=3$ (odd, normalized)")
    ax1.plot(th, M5 / np.max(np.abs(M5)), lw=1.9, ls="--", color="#0D9488", label=r"$m=5$ (odd, normalized)")
    mu4_scaled = 2.0 * (mu4 - mu4.min()) / (mu4.max() - mu4.min()) - 1.0
    ax1.plot(th, mu4_scaled, lw=2.1, color="#DC2626", label=r"$m=4$ (quartic $\mu_4$, rescaled)")

    for ang in (np.pi / 2.0, 3.0 * np.pi / 2.0):
        idx_ang = int(np.argmin(np.abs(th - ang)))
        ax1.scatter([ang], [mu4_scaled[idx_ang]], s=80, marker="*", c="#FF3B30",
                    edgecolors="#111111", zorder=7)
        ax1.axvline(ang, ls=":", lw=1.1, color="#DC2626", alpha=0.65)

    ax1.set_xlim(0, 2 * np.pi)
    ax1.set_ylim(-1.18, 1.28)
    ax1.set_xticks(np.arange(5) * np.pi / 2.0, ["0", r"$\pi/2$", r"$\pi$", r"$3\pi/2$", r"$2\pi$"])
    ax1.set_xlabel(r"Weighted Great-Circle Angle $\theta$", fontsize=9.8)
    ax1.set_ylabel("Normalized Objective", fontsize=9.8)
    ax1.set_title(r"(b) Odd vs. Quartic Landscape ($p=(\frac{2}{5},\frac{2}{5},\frac{1}{5})$)",
                  fontsize=10.5, fontweight="bold", color="#0F172A")
    ax1.legend(loc="upper right", fontsize=7.9, frameon=True, facecolor="#F8FAFC", edgecolor="#CBD5E1")
    ax1.grid(axis="y", alpha=0.2)
    ax1.spines[["top", "right"]].set_visible(False)

    # ---------------------------------------------------------
    # Panel (c): Sixth-Order Concentration Phase Diagram D_6(P, A) = 0
    # Zoomed onto the critical weight window [0.373, 0.388] containing
    # the root P_num ≈ 0.3770, P = 19/50 = 0.380, and asymptote P = 5/13 ≈ 0.3846
    # ---------------------------------------------------------
    ax2 = axes[2]
    P_grid = np.linspace(0.373, 0.388, 500)
    A_grid = np.linspace(0.02, 5.5, 500)
    PP, AA = np.meshgrid(P_grid, A_grid)
    D6 = (
        720.0 * (10.0 * PP ** 3 - 10.0 * PP ** 2 + 5.0 * PP - 1.0) / (PP ** 2 * (1.0 - PP) ** 2)
        + 120.0 * AA * (13.0 * PP - 5.0) / (PP * (1.0 - PP))
    )
    ax2.contourf(
        PP, AA, np.sign(D6),
        levels=[-1.5, 0.0, 1.5],
        colors=["#DBEAFE", "#FEE2E2"],
        alpha=0.92,
    )
    ax2.contour(PP, AA, D6, levels=[0.0], colors=["#0F172A"], linewidths=2.2)

    # Vertical asymptote P = 5/13
    P_asymp = 5.0 / 13.0
    ax2.axvline(P_asymp, ls=":", lw=1.4, color="#64748B")
    ax2.text(P_asymp + 0.0003, 0.45, r"Asymptote $P = \frac{5}{13}$",
             fontsize=7.8, color="#475569", rotation=90, va="bottom", ha="left")

    # Highlight trajectory P = 19/50 = 0.380 crossing A_* = 1180/589 ≈ 2.0034
    P0 = 19.0 / 50.0
    A_star = 1180.0 / 589.0
    ax2.axvline(P0, ls="--", lw=1.3, color="#334155")
    ax2.scatter([P0], [0.85], s=55, marker="o", c="#DC2626", edgecolors="white", linewidths=0.9, zorder=7)
    ax2.scatter([P0], [3.85], s=105, marker="*", c="#1D4ED8", edgecolors="#111111", linewidths=0.9, zorder=7)
    ax2.scatter([P0], [A_star], s=62, marker="D", c="#F59E0B", edgecolors="#111111", linewidths=0.9, zorder=8)

    ax2.annotate(
        r"$A_* = \frac{1180}{589} \approx 2.003$" + "\n" + r"at $P = \frac{19}{50} = 0.380$",
        xy=(P0, A_star), xytext=(0.3818, 2.15), fontsize=8.0,
        arrowprops=dict(arrowstyle="->", lw=1.0, color="#0F172A"),
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#CBD5E1", lw=0.8),
        fontweight="bold", color="#0F172A", va="center",
    )
    ax2.text(0.3768, 4.75, "Strict Local Maximum\n" + r"($D_6(P, A) < 0$)",
             fontsize=8.3, ha="center", va="center", color="#1E3A8A", fontweight="bold")
    ax2.text(0.3845, 4.75, "Strict Local Minimum\n" + r"($D_6(P, A) > 0$)",
             fontsize=8.3, ha="center", va="center", color="#991B1B", fontweight="bold")

    ax2.set_xlim(0.373, 0.388)
    ax2.set_ylim(0.02, 5.5)
    ax2.set_xticks([0.374, 0.377, 0.380, 0.383, 0.386])
    ax2.set_xlabel(r"Vertex Weight $P = p_i$ (transition window)", fontsize=9.8)
    ax2.set_ylabel(r"Total Concentration $A = \sum_j \alpha_j$", fontsize=9.8)
    ax2.set_title(r"(c) Order-Six Vertex Transition $D_6(P, A) = 0$",
                  fontsize=10.5, fontweight="bold", color="#0F172A")
    ax2.spines[["top", "right"]].set_visible(False)

    fig.suptitle(
        "Even-Order Landscape Bifurcations Driven by Asymmetric Weights ($m = 4$) and Concentration ($m = 6$)",
        fontsize=12.8, fontweight="bold", y=0.955, color="#0F172A",
    )

    ASSETS_DIR.mkdir(parents=True, exist_ok=True)
    out_path = ASSETS_DIR / "phase_diagrams.png"
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    make_figure_3d_spheres()
    make_figure_phase_diagrams()
