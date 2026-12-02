DIRICHLET MOMENT TENSORS — research manuscript, version 0.1

Contents
  main.tex          Self-contained LaTeX manuscript (inline bibliography).
  landscapes.pdf    Vector figure included in the manuscript.
  verify.py         Deterministic verification and figure-generation script.
  odd_checks.csv    Population-moment checks at odd orders 3, 5, 7, 9.
  quartic_checks.csv  Generic quartic critical-line checks.
  sixth_checks.csv  Sixth-order curvature checks.

Compile the manuscript (no BibTeX or internet access needed):
  pdflatex main.tex
  pdflatex main.tex

Reproduce the checks:
  python -m pip install numpy scipy sympy mpmath matplotlib
  python verify.py
The script evaluates population moments by a direct multinomial expansion,
not a Monte Carlo estimate. The fifth-moment counterexample uses exact
symbolic arithmetic. Other checks use floating-point derivatives of that
expansion. They do not replace the analytic proofs.

Before public submission:
  Replace the author and date placeholders with actual information.
  Review the derivations independently, especially Theorems 3.2 and 3.5
  and the generic quartic classification in Section 4. Verify current
  related literature and the status/version of the cited preprints.
  This manuscript analyzes population central moments under exact whitening
  and strictly positive Dirichlet parameters. The local optimality of all
  degenerate quartic points and a full higher-even-order classification
  remain open. Finite-sample recovery and convergence are not claimed.
  The manuscript was prepared with AI assistance. The actual author(s)
  should verify all mathematical content and follow the submission venue's
  applicable disclosure rules.
