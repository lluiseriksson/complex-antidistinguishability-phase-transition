# Complex Spherical-Code Lifting, Exact Real-vs.-Complex Quadratic Separation, and the Fixed-Dimension Phase Transition for Quantum State Antidistinguishability

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20%7C%2030%20Theorems%20%7C%200%20sorry-brightgreen.svg)](lean/ComplexAntidistinguishabilityPhaseTransition.lean)
[![Exact-Q Verification](https://img.shields.io/badge/Exact--Q%20AST--Pure-C01--C16%20ALL%20PASS-success.svg)](verify_complex_phase_transition.py)

Companion formalization and exact rational verification artifact resolving **Open Problems 1 and 3** of *Exact Two-Sided $\Theta(1/\ln n)$ Asymptotic Law and Unconditional Convergence $\lim_{n\to\infty} c_{\mathrm{opt}}(n) = 1$ for Quantum State Antidistinguishability* (`ARR-2026-417E7GZQZC82YSPM`).

## Main Results

1. **Theorem 1 (Complex Uniform-Polar Lifting, $2\times$ Asymptotic Gain, & Half-Dimension Cones):**
   Lifting spherical codes on $S^{2D-1} \subset \mathbb{R}^{2D} \cong \mathbb{C}^D$ into $\mathbb{C}^{D+1}$ doubles the ambient packing dimension while preserving $\operatorname{Tr}_{\mathbb{C}}(Z_\varepsilon) = 1 - D t > 0$, strictly doubling the asymptotic lower constant to
   $$\liminf_{n\to\infty}\,(\ln n)\bigl(1 - c_{\mathrm{opt}}(n)\bigr) \;\ge\; \max_{\rho\in(0,1)} (1-\rho)\ln\frac{1}{1-\rho^2} \;\approx\; 0.206834 \quad \left(\frac{1}{4}\ln\frac{16}{7} \approx 0.206670\text{ at }\rho=\tfrac{3}{4}\right),$$
   narrowing the dimension-free corridor from $25.6\times$ to $12.78\times$, and lifting classical cones into half the Hilbert-space dimension: exact qutrit $D_4$ ($c_{\mathrm{opt}}^{\mathbb{C}}(24, 3) \le \sqrt{13/18} \approx 0.8498$), ququint $E_8$ ($c_{\mathrm{opt}}^{\mathbb{C}}(240, 5) \le \sqrt{41/50} \approx 0.9055$, $22.58\times$ real cone), and Leech $\Lambda_{24}$ in $\mathbb{C}^{13}$ ($c_{\mathrm{opt}}^{\mathbb{C}}(196{,}560, 13) \le \sqrt{157/169} \approx 0.9638$, **$7{,}107\times$** real cone).
2. **Theorem 2 (Exact Fixed-Dimension Scaling & Critical Phase Transition Along $d - 1 = \kappa\ln n$):**
   Via the projective affine chart $u_i = v_i/a_i \in B_{\mathbb{C}^{d-1}}(0, \sqrt{t})$, the complex Lagrange identity $1 - |\langle\psi_1|\psi_2\rangle|^2 \ge a_1^2 a_2^2 \|u_1 - u_2\|_2^2$, and the zero-partition polar Lipschitz bound $|a_1 - a_2| \le \|v_1 - v_2\|_2$:
   $$\frac{d-1}{2d^2}\,n^{-\frac{1}{d-1}} \;\le\; 1 - c_{\mathrm{opt}}^{\mathbb{C}}(n, d) \;\le\; \frac{C_d}{d-1}\,n^{-\frac{1}{d-1}}\bigl(1 + o(1)\bigr), \qquad C_d := \min_{m\ge 2}\frac{2m}{(m-1)^{1 - 1/(d-1)}} \in (2, 4],$$
   with continuous phase-transition envelope along $d - 1 = \kappa\ln n$ peaking at $\kappa = 1$ ($1/(2e) \approx 0.18394$).
3. **Theorem 3 (Universal Quadratic Real-vs.-Complex Separation):**
   For every fixed dimension $d \ge 2$, $1 - c_{\mathrm{opt}}^{\mathbb{R}}(n, d) = \Theta_d(n^{-2/(d-1)})$, establishing $1 - c_{\mathrm{opt}}^{\mathbb{C}}(n, d) = \Theta_d(\sqrt{1 - c_{\mathrm{opt}}^{\mathbb{R}}(n, d)})$.
4. **Theorem 4 (Exact Qubit Laws, $d = 2$):**
   Exact real qubit closed form $c_{\mathrm{opt}}^{\mathbb{R}}(n, 2) = \cos\!\left(\frac{\pi}{2(n-1)}\right)$ for all $n \ge 3$, and complex open-Bloch-hemisphere reduction giving $c_{\mathrm{opt}}^{\mathbb{C}}(3, 2) = \frac{1}{2}$, $c_{\mathrm{opt}}^{\mathbb{C}}(4, 2) = c_{\mathrm{opt}}^{\mathbb{C}}(5, 2) = \frac{1}{\sqrt{2}} < c_{\mathrm{opt}}^{\mathbb{C}}(6, 2)$ and the Fejes Tóth asymptotic $\lim_{n\to\infty} n(1 - c_{\mathrm{opt}}^{\mathbb{C}}(n, 2)) = \frac{\pi}{2\sqrt{3}}$.

## Verification & Reproducibility

- **Lean 4.36.0 (`lean/ComplexAntidistinguishabilityPhaseTransition.lean`):** 30 constructive zero-import theorems (`0 sorry`, `0 Classical.choice`, `-DwarningAsError=true`).
- **AST-Pure Exact-$\mathbb{Q}$ (`verify_complex_phase_transition.py`, `C01–C16`) + `pytest` (`tests/test_adversarial.py`, `77` checks):** Zero floating-point arithmetic, exact Pell-parameterized complex unit lifts and $2d\times 2d$ $\mathrm{LDL}^\top$ strict positivity for $D_4, E_8, G_{24}$, projective affine charts, and qubits.

## License

MIT License — see [LICENSE](LICENSE).
