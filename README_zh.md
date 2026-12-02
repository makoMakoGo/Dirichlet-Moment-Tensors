<div align="center">

# Dirichlet 矩张量的实本征结构与球面优化景观
### *On the Real Eigenstructure and Optimization Landscape of Dirichlet Moment Tensors*

**[English](README.md)** | **简体中文**

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0-2563EB?logo=lean&logoColor=white)](lean/) [![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-0D9488)](lean/lakefile.toml) [![Proof Status](https://img.shields.io/badge/Formal_Proofs-0_sorry-16A34A)](lean/README.md) [![Verification](https://img.shields.io/badge/Python_Checks-Deterministic-F59E0B)](scripts/verify.py)

<br/>

<img src="assets/banner.png" alt="奇数阶单纯形莫尔斯流场与偶数阶重顶点势阱分岔的概念示意" width="92%"/>

*概念导览：奇数阶下内接单纯形顶点锁定的全局 Morse 结构（左）与偶数阶下重顶点内凹成阱、中间隆起非顶点极值脊的对称性破缺分岔（右）。*

</div>

---

## 项目简介

本仓库包含论文 *On the Real Eigenstructure and Optimization Landscape of Dirichlet Moment Tensors* 的完整 LaTeX 手稿、确定性数值/符号检验脚本，以及基于 **Lean 4 + Mathlib (`v4.36.0`)** 的**零 `sorry` 形式化证明工程**。

本文严格给出了任意正参数 $`\alpha \in \mathbb{R}_{>0}^n`$ 下中心化、白化仿射 Dirichlet 分布 $`\operatorname{Dir}(\alpha)`$ 在任意阶数 $`m \ge 3`$ 的未修改中心矩张量 $`\mathcal{D}_m = \mathbb{E}[X^{\otimes m}]`$ 的实 Z-本征结构与全局球面 Morse 景观。该理论统一并推广了均匀单纯形三阶矩顶点恢复理论（Anderson, Goyal & Rademacher, COLT 2013）与等权重正单纯形张量谱理论（Müller, Robeva & Usevich, SIMAX 2022; Czapliński, Raasch & Steinberg, AAM 2023; Wang, 2026），并顺带完整解决了 Wang & Zhang (2025) 提出的全阶幂和等价猜想（Conjecture 1）及高阶、非对称公开问题。

---

## 核心图解：奇偶阶景观二分性

![三维球面矩景观对比](assets/3d_spherical_landscapes.png)

> **图 1 — $`S^2`$ 上的精确三维总体矩景观 $`f_m(v) = \mathbb{E}[(v^\top X)^m]`$（$`n = 4`$，$`\alpha = (4, 4, 1.5, 1.5)`$）。**
> - **(a) 奇数阶 $`m = 3`$**：驻点集精确由 $`2^4 - 2 = 14`$ 个非退化二划分点构成（$`4`$ 个顶点严格局部极大、$`6`$ 个严格鞍点、$`4`$ 个对径严格局部极小）。
> - **(b) 偶数阶 $`m = 4`$**：两个重权重顶点（$`p_1 = p_2 = 4/11 > 1/3`$）翻转为严格局部极小，并在二者之间分岔出非顶点三水平严格局部极大（共 $`26`$ 个有向驻点 / $`13`$ 条本征线）。
> - **(c) 奇数阶 $`m = 5`$**：尽管 $`f_5`$ 中混入低阶交叉矩项，其全部驻点位置与 Morse 惯性指数仍精确锁定在与 $`m = 3`$ 完全一致的 $`14`$ 个二划分方向上。

![偶阶权重与浓度相变相图](assets/phase_diagrams.png)

> **图 2 — 偶数阶下由非对称权重（$`m = 4`$）与总浓度（$`m = 6`$）驱动的景观相变。**
> - **(a)** 四阶严格局部极大本征线计数 $`N_{\max}^{(4)} = n - k + \binom{k}{2}`$（其中 $`k = \lvert\{i : p_i > 1/3\}\rvert`$）在 $`n = 4`$ 对称切片 $`p_3 = p_4 = (1 - p_1 - p_2)/2`$ 上的精确分界相图（虚线为临界超平面 $`p_i = 1/3`$）。
> - **(b)** $`p = (2/5, 2/5, 1/5)`$ 加权大圆截面对比：奇数阶 $`m \in \{3, 5\}`$ 共享相同的顶点极值，而四阶 $`m = 4`$ 将重顶点变为局部极小并在 $`\theta = \pi/2, 3\pi/2`$ 处产生非顶点局部极大。
> - **(c)** 六阶单点集方向曲率相图 $`D_6(P, A) = 0`$：固定相对权重 $`P = 19/50`$，仅增大总浓度 $`A = \sum_i \alpha_i`$ 跨过精确阈值 $`A_* = 1180/589`$，即可使顶点 $`v_{\{i\}}`$ 从严格局部极小翻转为严格局部极大。

---

## 核心数学结论速览

| 研究情形 | 阶数与参数范围 | 实驻点 / 本征线计数 | 球面景观与核心机制 |
| :--- | :--- | :--- | :--- |
| **对称幂和函数等价** | $`m \in \{5, 6\}`$，$`\alpha_i = \alpha > 0`$ | 函数等价成立 **当且仅当 $`n < m`$** | 初等对称多项式 $`e_5, e_6`$ 在 $`n < m`$ 时恒为零，在 $`n \ge m`$ 时非零并破坏幂和正比/仿射性（Prop. 2.3）。 |
| **任意奇数阶** | 任意奇阶 $`m \ge 3`$，任意 $`\alpha \in \mathbb{R}_{>0}^n`$ | 恒为 $`2^n - 2`$ 个有向驻点（$`2^{n-1} - 1`$ 条线） | 全局非退化 Morse 函数，惯性指数 $`(\lvert S \rvert - 1, n - \lvert S \rvert - 1, 0)`$；$`n`$ 个严格局部极大恒恢复重心坐标；$`p_i > 1/2`$ 时 $`\lambda_3(\{i\}) < 0`$（Thms. 3.2, 3.5; Cors. 3.3, 3.6, 3.7）。 |
| **一般偶数阶上界** | 任意偶阶 $`m \ge 4`$，任意 $`\alpha \in \mathbb{R}_{>0}^n`$ | 每个驻点仅取 **$`2`$ 或 $`3`$** 个不同坐标值 | $`g_t'''(s) > 0`$ 排除四水平及以上驻点；所有二水平向量 $`t^S`$ 在任意偶阶仍为驻点（Thm. 4.1）。 |
| **四阶完整分类** | $`m = 4`$，通用条件 $`\sum_{i\in S} p_i \neq 1/3`$ | $`(3^{n-1} - 1)/2`$ 条本征线（$`3^{n-1} - 1`$ 个单位向量） | 二块与三块划分穷尽驻点集；$`P = Q = R = 1/3`$ 上出现连续临界圆；严格局部极大线数精确等于 $`n - k + \binom{k}{2}`$（Thms. 4.2, 4.4; Cors. 4.3, 4.5）。 |
| **六阶浓度相变** | $`m = 6`$，任意 $`\alpha \in \mathbb{R}_{>0}^n`$ | 由相对权重 $`p`$ 与总浓度 $`A`$ 共同决定 | 给出顶点曲率闭式 $`D_6(P, A)`$；固定 $`p`$ 仅调节 $`A`$ 即可翻转顶点局部最优性（如 $`P = 19/50`$, $`A_* = 1180/589`$；Prop. 4.7）。 |

---

## Lean 4 形式化验证（零 `sorry`）

论文第 2–4 节全部主定理链已在 [`lean/`](lean/) 目录下使用 **Lean 4 (`v4.36.0`)** 与 **Mathlib (`v4.36.0`)** 完成形式化证明。全库编译**零 `sorry`**，经 `lake env lean` 内核级 `#print axioms` 审计，全部 35 条主结论仅依赖 Lean 标准基础公理（`propext`、`Classical.choice`、`Quot.sound`）。

| Lean 模块 | 对应论文章节 | 主要形式化内容 |
| :--- | :--- | :--- |
| [`Model.lean`](lean/DirichletMomentTensors/Model.lean) | Sec. 2.1–2.3, Cor. 3.3 | 加权单纯形等距基（`Lemma 2.1`）、全阶累积量-矩递推、球面矩公式 $`M_1,\dots,M_6`$、三阶本征值闭式 $`\lambda_3(S)`$ |
| [`Thresholds.lean`](lean/DirichletMomentTensors/Thresholds.lean) | Sec. 2.4 | 全阶 Newton 恒等式、五阶（$`n \in \{3,4\}`$）与六阶（$`n \in \{3,4,5\}`$）充要维数阈值、精确有理反例比值 $`1/315`$ 与 $`101/32130`$ |
| [`OddOrder.lean`](lean/DirichletMomentTensors/OddOrder.lean) | Sec. 3.1–3.5, Sec. 4.1 | Size-bias 偏导与乘子恒等式（`Lemma 3.1`）、由 Euler Gamma 积分推出 $`g_t'' > 0`$ 与 $`g_t''' > 0`$、奇阶完整分类（`Thm. 3.2`）、Hessian 谱与 Morse 判别（`Thm. 3.5`）、偶阶 $`\{2,3\}`$-水平界（`Thm. 4.1`） |
| [`EvenOrder.lean`](lean/DirichletMomentTensors/EvenOrder.lean) | Sec. 4.2–4.5 | 四阶划分完整表示（`Thm. 4.2`）、$`(3^{n-1}-1)/2`$ 计数（`Cor. 4.3`）、四阶惯性指数与极大值计数 $`n - k + \binom{k}{2}`$（`Thm. 4.4`, `Cor. 4.5`）、六阶顶点浓度相变（`Prop. 4.7`） |

完整的论文编号与 Lean 4 定理声明逐条对照表见 [**`lean/README.md`**](lean/README.md)。

---

## 目录结构

```text
Dirichlet_Moment_Tensors/
├── README.md                        # 英文主文档（默认入口）
├── README_zh.md                     # 简体中文主文档
├── assets/                          # 仓库顶部概念头图与 300 DPI 数值景观/相变插图
│   ├── banner.png
│   ├── 3d_spherical_landscapes.png
│   └── phase_diagrams.png
├── latex/
│   ├── main.tex                     # 论文 LaTeX 源码（内嵌参考文献）
│   └── figures/
│       └── landscapes.pdf           # 正文嵌入矢量图
├── lean/                            # Lean 4 + Mathlib (v4.36.0) 形式化工程（0 sorry）
│   ├── README.md                    # 论文主定理与 Lean 声明对照表
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── lake-manifest.json
│   ├── DirichletMomentTensors.lean
│   └── DirichletMomentTensors/
│       ├── Model.lean
│       ├── Thresholds.lean
│       ├── OddOrder.lean
│       └── EvenOrder.lean
├── scripts/
│   ├── verify.py                    # 独立于解析引理的多项式展开数值/符号检验与论文绘图脚本
│   └── make_readme_figures.py       # 生成 assets/*.png 的确定性绘图脚本
└── docs/
    └── README.original.txt          # 初稿归档说明与投稿前自查清单
```

---

## 快速复现指南

### 1. 编译核验 Lean 4 形式化证明
安装 [`elan`](https://github.com/leanprover/elan) 后（会自动根据 `lean-toolchain` 选择 `leanprover/lean4:v4.36.0`）：

```bash
cd lean
lake exe cache get   # 首次构建拉取 Mathlib 预编译缓存
lake build
```

### 2. 运行数值与符号检验及重绘插图
依赖 Python 3 及 `numpy`、`scipy`、`sympy`、`mpmath`、`matplotlib`：

```bash
python scripts/verify.py
python scripts/make_readme_figures.py
```

`scripts/verify.py` 直接从多项式展开出发（独立于解析引理 3.1 与 3.4），逐一检验 344 个奇阶有向驻点、114 条通用四阶本征线、均匀对称退化临界圆、五/六阶 Newton 符号约化以及六阶浓度相变阈值 $`A_* = 1180/589`$。

### 3. 编译 LaTeX 论文 PDF
`latex/main.tex` 内嵌全部参考文献，无需 BibTeX，直接运行三遍 `pdflatex`：

```bash
cd latex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
