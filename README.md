# Dirichlet Moment Tensors

英文数学预印本 *On the Real Eigenstructure and Optimization Landscape of Dirichlet Moment Tensors* 源码、确定性数值/符号验证脚本与 **Lean 4 + Mathlib (`v4.36.0`)** 零 `sorry` 形式化证明工程。

## 目录结构

```text
Dirichlet_Moment_Tensors/
├── README.md                 项目总览与复现入口
├── latex/
│   ├── main.tex              论文主文件（内嵌参考文献）
│   └── figures/
│       └── landscapes.pdf    论文嵌入矢量图
├── lean/
│   ├── README.md             论文主定理与 Lean 4 声明逐条对照表
│   ├── lakefile.toml         Lake 工程配置（依赖 Mathlib v4.36.0）
│   ├── lean-toolchain        Lean 工具链版本锁定（leanprover/lean4:v4.36.0）
│   ├── lake-manifest.json    依赖精确哈希锁定
│   ├── DirichletMomentTensors.lean
│   └── DirichletMomentTensors/
│       ├── Model.lean        Sec. 2.1–2.3, Cor. 3.3：加权单纯形等距基与全阶矩递推
│       ├── Thresholds.lean   Sec. 2.4：Newton 恒等式与五、六阶精确维数阈值（Prop. 2.3）
│       ├── OddOrder.lean     Sec. 3 & 4.1：奇阶完整本征谱、Morse 惯性指数与偶阶三水平界
│       └── EvenOrder.lean    Sec. 4.2–4.5：四阶划分分类、局部极大计数与六阶浓度相变
├── scripts/
│   └── verify.py             独立于解析引理的多项式展开数值/符号检验与绘图脚本
└── docs/
    └── README.original.txt   初稿归档说明与投稿前自查清单
```

本地生成与参考输出目录（保留在磁盘，由 `.gitignore` 排除，不进入 Git）：
- `output/pdf/Dirichlet_Moment_Tensors.pdf`：本地编译生成的预印本 PDF
- `results/`：初稿附带的奇数阶、四阶与六阶参考检验 CSV
- `build/`：LaTeX 编译中间文件（`build/latex/`）与 `verify.py` 默认输出（`build/verification/`）
- `lean/.lake/`：Mathlib 预编译缓存与 Lake 构建产物

---

## 1. 编译 LaTeX 预印本

从项目根目录在 PowerShell 运行（注意为含 `=` 的 `pdflatex` 参数加引号）：

```powershell
Push-Location .\latex
try {
    New-Item -ItemType Directory -Force -Path ../build/latex, ../output/pdf | Out-Null
    foreach ($pass in 1..3) {
        & 'C:\Roooots\TexLiveee\bin\windows\pdflatex.exe' -interaction=nonstopmode -halt-on-error -file-line-error "-output-directory=../build/latex" "-jobname=Dirichlet_Moment_Tensors" main.tex
        if ($LASTEXITCODE -ne 0) { throw "pdfLaTeX failed on pass $pass" }
    }
    Copy-Item ../build/latex/Dirichlet_Moment_Tensors.pdf ../output/pdf/ -Force
} finally {
    Pop-Location
}
```

在 Overleaf 中，将 `latex/` 下的 `main.tex` 与 `figures/` 放在项目根目录，以 `main.tex` 为主文件并选择 pdfLaTeX 即可编译。

---

## 2. 验证 Lean 4 形式化证明

全篇第 2–4 节主定理链已在 Lean 4（`v4.36.0`）+ Mathlib（`v4.36.0`）中完成形式化验证，无任何 `sorry` 或自定义公理。定理级映射表见 [lean/README.md](lean/README.md)。

```powershell
$env:ELAN_HOME = 'C:\Roooots\elan'
$env:PATH = "C:\Roooots\elan\bin;$env:PATH"
Push-Location .\lean
try {
    # 首次克隆且本地无 .lake 缓存时执行一次：lake exe cache get
    lake build
} finally {
    Pop-Location
}
```

---

## 3. 复现数值与符号检验

使用本地分析环境直接展开多项式矩并检验梯度残差、约束 Hessian 惯性指数、五/六阶对称多项式符号恒等式及生成矢量图：

```powershell
& 'C:\Roooots\miniConda\envs\daily\python.exe' .\scripts\verify.py
```

输出默认写入 `build/verification/`（可通过 `--output-dir` 指定路径）。
