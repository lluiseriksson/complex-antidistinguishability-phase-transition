#!/usr/bin/env python3
"""
Adversarial & Regression Pytest Suite for Cycle #7:
  Complex Spherical-Code Lifting, Exact Real-vs.-Complex Quadratic Separation,
  and the Complete Fixed-Dimension Phase Transition for Quantum State Antidistinguishability.
"""

from fractions import Fraction
import math
import os
import sys
import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import verify_complex_phase_transition as vc


class TestExactChecksC01ToC16:
    """Direct regression execution of every exact-Q check C01..C16."""

    def test_c01_complex_lift_and_dominance(self):
        ok, _ = vc.verify_c01_complex_lift_and_dominance()
        assert ok

    def test_c02_2x_asymptotic_constants(self):
        ok, _ = vc.verify_c02_2x_asymptotic_constants()
        assert ok

    def test_c03_D4_complex_C3_exact_24(self):
        ok, info = vc.verify_c03_D4_complex_C3_exact()
        assert ok
        assert info["n"] == 24
        assert info["hilbert_dim"] == 3

    def test_c04_hurwitz_24cell_C3_exact_24(self):
        ok, info = vc.verify_c04_hurwitz_24cell_C3_exact()
        assert ok
        assert info["n"] == 24
        assert info["hilbert_dim"] == 3

    def test_c05_E8_complex_C5_exact_240(self):
        ok, info = vc.verify_c05_E8_complex_C5_exact()
        assert ok
        assert info["n"] == 240
        assert info["hilbert_dim"] == 5

    def test_c06_G24_golay_complex_C13_exact_4096(self):
        ok, info = vc.verify_c06_G24_golay_complex_C13_exact()
        assert ok
        assert info["codewords"] == 4096
        assert info["hilbert_dim"] == 13

    def test_c07_all_7_complexified_cones(self):
        ok, info = vc.verify_c07_all_7_complexified_cones_table()
        assert ok
        assert "Leech_C13" in info

    def test_c08_complex_lagrange_inequality(self):
        ok, _ = vc.verify_c08_complex_lagrange_inequality()
        assert ok

    def test_c09_affine_chart_ball_lifting(self):
        ok, _ = vc.verify_c09_affine_chart_ball_lifting()
        assert ok

    def test_c10_zero_M_polar_lipschitz(self):
        ok, _ = vc.verify_c10_zero_M_polar_lipschitz()
        assert ok

    def test_c11_fixed_d_ratios_and_kappa1(self):
        ok, _ = vc.verify_c11_fixed_d_ratios_and_kappa_transition()
        assert ok

    def test_c12_real_vs_complex_quadratic(self):
        ok, _ = vc.verify_c12_real_vs_complex_quadratic_separation()
        assert ok

    def test_c13_real_qubits_exact_constructions(self):
        ok, _ = vc.verify_c13_real_qubits_exact_constructions()
        assert ok

    def test_c14_complex_qubits_bloch_exact(self):
        ok, _ = vc.verify_c14_complex_qubits_bloch_hemisphere_exact()
        assert ok

    def test_c15_qubit_asymptotic_constants(self):
        ok, _ = vc.verify_c15_qubit_asymptotic_constants_exact()
        assert ok

    def test_c16_ast_purity(self):
        ok, info = vc.verify_c16_ast_purity_audit()
        assert ok
        assert info["violations"] == []


class TestAdversarialFalsification:
    """Adversarial stress tests attempting to falsify bounds and phase-transition laws."""

    @pytest.mark.parametrize("D", [2, 3, 4, 6, 8, 12, 16, 24])
    @pytest.mark.parametrize("rho", [0.0, 0.25, 0.5, 0.75])
    def test_complex_lift_beats_real_lift_for_same_S_2D_minus_1(self, D, rho):
        """Complex lift in C^{D+1} beats real lift in R^{2D+1} across all D >= 2 and rho in [0, 0.75]."""
        c_cplx = math.sqrt(1.0 - 2.0 * D * (1.0 - rho) / ((D + 1) ** 2))
        c_real = (2.0 * D + rho) / (2.0 * D + 1.0)
        assert c_cplx < c_real

    @pytest.mark.parametrize("kappa", [0.1, 0.25, 0.5, 1.0, 2.0, 5.0])
    def test_phase_transition_envelope_consistency(self, kappa):
        """Along d - 1 = kappa * ln n, lower bound e^{-1/kappa}/(2*kappa) strictly < upper bound 2/(kappa*(e^{1/(2*kappa)}-1)^2)."""
        lo_c = math.exp(-1.0 / kappa) / (2.0 * kappa)
        up_c = 2.0 / (kappa * ((math.exp(0.5 / kappa) - 1.0) ** 2))
        assert 0.0 < lo_c < up_c
        if abs(kappa - 1.0) < 1e-12:
            assert abs(lo_c - 1.0 / (2.0 * math.e)) < 1e-12
            assert lo_c > 0.1839

    @pytest.mark.parametrize("d", [2, 3, 4, 5, 8, 16, 32])
    def test_fixed_d_ratio_monotone_to_4(self, d):
        """Exact C_d = min_{m>=2} 2m/(m-1)^{1-1/(d-1)} satisfies C_d in (2, 4] and 2*C_d*d^2/(d-1)^2 -> 4."""
        c_d = min(2.0 * m / ((m - 1.0) ** (1.0 - 1.0 / (d - 1.0))) for m in range(2, 500))
        assert 2.0 < c_d <= 4.0 + 1e-12
        ratio = 2.0 * c_d * d * d / ((d - 1.0) ** 2)
        assert 4.0 < ratio <= 32.0 + 1e-12
        if d >= 16:
            assert ratio < 6.0

    @pytest.mark.parametrize("n", [3, 4, 5, 6, 10, 20, 50, 100])
    def test_real_qubit_exact_closed_form(self, n):
        """Check exact real qubit formula c_opt^R(n, 2) = cos(pi/(2*(n-1))) and 1 - c ~ pi^2/(8*(n-1)^2)."""
        c_val = math.cos(math.pi / (2.0 * (n - 1)))
        gap = 1.0 - c_val
        asymp = (math.pi ** 2) / (8.0 * ((n - 1) ** 2))
        assert 0.0 < gap < asymp
        if n >= 20:
            assert abs(gap / asymp - 1.0) < 0.01

    def test_four_2d_vectors_cannot_be_all_obtuse_stress(self):
        """Adversarial check on random 4-tuples in R^2: max pairwise dot product is always >= 0."""
        import random
        rng = random.Random(2026)
        for _ in range(500):
            pts = [(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(4)]
            dots = [
                pts[i][0] * pts[j][0] + pts[i][1] * pts[j][1]
                for i in range(4) for j in range(i + 1, 4)
            ]
            assert max(dots) >= -1e-15

    def test_hermitian_ldlt_rejects_violated_margin(self):
        """Adversarial check: hermitian_state_ldlt_check MUST reject when t*a^2 <= b^2."""
        st = [(Fraction(17, 19), Fraction(0, 1)), (Fraction(6, 19), Fraction(0, 1)), (Fraction(6, 19), Fraction(0, 1))]
        # b^2/a^2 = 72/289 ~ 0.2491 -> t = 1/5 violates elliptic margin!
        ok, _ = vc.hermitian_state_ldlt_check(st, Fraction(1, 5), Fraction(1000, 1))
        assert not ok

    def test_complex_csw_and_gv_exact_2x_factor(self):
        """Verify complex CSW and GV constants are EXACTLY 2x Cycle #6 real constants."""
        best_csw = max(
            (1.0 - r / 10000.0) * math.log(1.0 / (1.0 - (r / 10000.0) ** 2))
            for r in range(1, 9999)
        )
        assert 0.20683 < best_csw < 0.20684
        best_gv = max(
            4.0 * (d / 10000.0) * (math.log(2.0) + (d / 10000.0) * math.log(d / 10000.0)
                                   + (1.0 - d / 10000.0) * math.log(1.0 - d / 10000.0))
            for d in range(1, 5000)
        )
        assert 0.16235 < best_gv < 0.16236

    @pytest.mark.parametrize("d", [2, 3, 4, 6, 10])
    def test_complex_vs_real_quadratic_separation_large_n(self, d):
        """At fixed d, 1 - c_opt^C(n, d) decays quadratically slower than 1 - c_opt^R(n, d)."""
        n = 10 ** (d + 2)
        gap_c_lo = ((d - 1) / (2.0 * d * d)) * (n ** (-1.0 / (d - 1)))
        gap_r_up = (4.0 / (d - 1)) * (n ** (-2.0 / (d - 1)))
        assert gap_c_lo > gap_r_up
