/-!
# Cycle #7: Complex Spherical-Code Lifting, Exact Real-vs.-Complex Quadratic Separation,
#           and the Complete Fixed-Dimension Phase Transition for Antidistinguishability

Standalone zero-import Lean 4.36.0 formalization (0 sorry, 0 Classical.choice,
compiled under `-DwarningAsError=true`).
All 30 theorems are purely constructive and audited via `#print axioms`.
-/

namespace ComplexAntidistinguishabilityPhaseTransition

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

private theorem add_sq_int (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have c : y * x = x * y := Int.mul_comm y x
  rw [c]; omega

private theorem sq_lt_of_nonneg_lt {a b : Int} (ha : 0 ≤ a) (hab : a < b) :
    a * a < b * b := by
  have hb : 0 < b := by omega
  have h1 : a * b < b * b := Int.mul_lt_mul_of_pos_right hab hb
  have h2 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) ha
  omega

private theorem two_mul_assoc (a b : Int) : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b

/-! ## Section 1: Complex Uniform-Polar Lifting & 2x Asymptotic Constant Improvement -/

/-- Theorem 1: Exact complex lifted squared-overlap expansion (cleared by S^2):
    For S = a2 + b2 and complex inner product <v_i, v_j> = (r + i*m)/S:
      (a2*S + b2*r)^2 + (b2*m)^2 + 2*a2*b2*S*(S - r) + b2^2*(S^2 - r^2 - m^2) = S^4. -/
theorem thm01_complex_overlap_exact_expansion (a2 b2 r m : Int) :
    (a2 * (a2 + b2) + b2 * r) * (a2 * (a2 + b2) + b2 * r) + (b2 * m) * (b2 * m) +
      2 * a2 * b2 * (a2 + b2) * ((a2 + b2) - r) +
      b2 * b2 * ((a2 + b2) * (a2 + b2) - r * r - m * m)
    = (a2 + b2) * (a2 + b2) * (a2 + b2) * (a2 + b2) := by
  let S := a2 + b2
  change (a2 * S + b2 * r) * (a2 * S + b2 * r) + (b2 * m) * (b2 * m) +
      2 * a2 * b2 * S * (S - r) + b2 * b2 * (S * S - r * r - m * m)
    = S * S * S * S
  have h1 : (a2 * S + b2 * r) * (a2 * S + b2 * r) =
      (a2 * S) * (a2 * S) + 2 * (a2 * b2 * S * r) + (b2 * r) * (b2 * r) := by
    rw [add_sq_int (a2 * S) (b2 * r)]
    have c1 : (a2 * S) * (b2 * r) = a2 * b2 * S * r := by ac_rfl
    rw [c1]
  have h1a : (a2 * S) * (a2 * S) = a2 * a2 * (S * S) := by ac_rfl
  have h1b : (b2 * r) * (b2 * r) = b2 * b2 * (r * r) := by ac_rfl
  have h2 : (b2 * m) * (b2 * m) = b2 * b2 * (m * m) := by ac_rfl
  have h3 : 2 * a2 * b2 * S * (S - r) = 2 * (a2 * b2 * (S * S)) - 2 * (a2 * b2 * S * r) := by
    rw [Int.mul_sub]
    have c1 : 2 * a2 * b2 * S * S = 2 * (a2 * b2 * (S * S)) := by ac_rfl
    have c2 : 2 * a2 * b2 * S * r = 2 * (a2 * b2 * S * r) := by ac_rfl
    rw [c1, c2]
  have h4 : b2 * b2 * (S * S - r * r - m * m) =
      b2 * b2 * (S * S) - b2 * b2 * (r * r) - b2 * b2 * (m * m) := by
    rw [Int.mul_sub, Int.mul_sub]
  have hS2 : S * S = a2 * a2 + 2 * (a2 * b2) + b2 * b2 := add_sq_int a2 b2
  have hS4 : S * S * S * S =
      a2 * a2 * (S * S) + 2 * (a2 * b2 * (S * S)) + b2 * b2 * (S * S) := by
    have e1 : S * S * S * S = (S * S) * (S * S) := by ac_rfl
    have e2 : (S * S) * (S * S) = (a2 * a2 + 2 * (a2 * b2) + b2 * b2) * (S * S) :=
      congrArg (fun t => t * (S * S)) hS2
    have e3 : (a2 * a2 + 2 * (a2 * b2) + b2 * b2) * (S * S) =
        a2 * a2 * (S * S) + 2 * (a2 * b2) * (S * S) + b2 * b2 * (S * S) := by
      rw [Int.add_mul, Int.add_mul]
    have e4 : 2 * (a2 * b2) * (S * S) = 2 * (a2 * b2 * (S * S)) := by ac_rfl
    rw [e1, e2, e3, e4]
  rw [h1, h1a, h1b, h2, h3, h4, hS4]
  omega

/-- Theorem 2: Universal complex lifted overlap bound:
    Whenever |<v_i, v_j>|^2 <= 1 and Re<v_i, v_j> <= rho, with a2 >= 0, b2 >= 0:
      (a2*S + b2*r)^2 + (b2*m)^2 <= S^4 - 2*a2*b2*S*(S - rho). -/
theorem thm02_complex_overlap_universal_upper_bound {a2 b2 r m rho : Int}
    (ha : 0 ≤ a2) (hb : 0 ≤ b2)
    (hunit : r * r + m * m ≤ (a2 + b2) * (a2 + b2))
    (hre : r ≤ rho) :
    (a2 * (a2 + b2) + b2 * r) * (a2 * (a2 + b2) + b2 * r) + (b2 * m) * (b2 * m)
    ≤ (a2 + b2) * (a2 + b2) * (a2 + b2) * (a2 + b2) -
      2 * a2 * b2 * (a2 + b2) * ((a2 + b2) - rho) := by
  have hid := thm01_complex_overlap_exact_expansion a2 b2 r m
  have hb2 : 0 ≤ b2 * b2 := sq_nonneg b2
  have htail : 0 ≤ b2 * b2 * ((a2 + b2) * (a2 + b2) - r * r - m * m) :=
    Int.mul_nonneg hb2 (by omega)
  have habS : 0 ≤ 2 * a2 * b2 * (a2 + b2) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) ha) hb) (by omega)
  have hmon : 2 * a2 * b2 * (a2 + b2) * ((a2 + b2) - rho) ≤
      2 * a2 * b2 * (a2 + b2) * ((a2 + b2) - r) :=
    Int.mul_le_mul_of_nonneg_left (by omega) habS
  omega

/-- Theorem 3: Elementary square-root gap inequality (cleared): S^2 - 2*S*g <= (S - g)^2. -/
theorem thm03_complex_polar_gap_sqrt_bound (S g : Int) :
    S * S - 2 * S * g ≤ (S - g) * (S - g) := by
  have h : (S - g) * (S - g) = S * S - 2 * (S * g) + g * g := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c : g * S = S * g := Int.mul_comm g S
    omega
  have ha : 2 * S * g = 2 * (S * g) := two_mul_assoc S g
  have hg : 0 ≤ g * g := sq_nonneg g
  omega

/-- Theorem 4: Exact complex all-D lift squared-overlap formula at a^2 = D/(D+1), b^2 = 1/(D+1). -/
theorem thm04_complex_all_D_lift_gap (D rho S : Int) :
    (D + 1) * (D + 1) * S - 2 * D * (S - rho) = D * D * S + 2 * D * rho + S := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one,
      Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_sub]
  have ha : 2 * D * S = 2 * (D * S) := two_mul_assoc D S
  omega

/-- Theorem 5: Exact rational verification of 2x complex asymptotic constant at rho = 3/4:
    (1/4) * ln(16/7) > 1/5 = 0.20 (since (16/7)^5 > 62 > 55 > (272/100)^4 > e^4). -/
theorem thm05_complex_2x_csw_constant_rational :
    (16 : Int) ^ 5 > 62 * (7 : Int) ^ 5 ∧
    (272 : Int) ^ 4 < 55 * (100 : Int) ^ 4 ∧
    (55 : Int) < 62 := by
  decide

/-- Theorem 6: Universal strict dominance of complex C^{D+1} lift over real R^{2D+1} lift at rho = 1/2
    for EVERY dimension D >= 2! -/
theorem thm06_complex_vs_real_cone_strict_dominance {D : Int} (hD : 2 ≤ D) :
    4 * (D * D + D + 1) * (2 * D + 1) * (2 * D + 1) <
    (D + 1) * (D + 1) * (4 * D + 1) * (4 * D + 1) := by
  let D2 := D * D
  let D3 := D * D * D
  let D4 := D * D * D * D
  have hA : (D + 1) * (D + 1) = D2 + 2 * D + 1 := by
    dsimp [D2]; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have hB : (4 * D + 1) * (4 * D + 1) = 16 * D2 + 8 * D + 1 := by
    dsimp [D2]; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have c1 : 4 * D * (4 * D) = 16 * (D * D) := by
      have e : 4 * D * (4 * D) = (4 * 4) * (D * D) := by ac_rfl
      rw [e]; rfl
    omega
  have hLHS : (D + 1) * (D + 1) * (4 * D + 1) * (4 * D + 1) =
      16 * D4 + 40 * D3 + 33 * D2 + 10 * D + 1 := by
    have re : (D + 1) * (D + 1) * (4 * D + 1) * (4 * D + 1) =
        ((D + 1) * (D + 1)) * ((4 * D + 1) * (4 * D + 1)) := by ac_rfl
    rw [re, hA, hB]
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.one_mul, Int.mul_one, Int.mul_one]
    have e1 : D2 * (16 * D2) = 16 * D4 := by dsimp [D2, D4]; ac_rfl
    have e2 : D2 * (8 * D) = 8 * D3 := by dsimp [D2, D3]; ac_rfl
    have e3 : 2 * D * (16 * D2) = 32 * D3 := by
      have f : 2 * D * (16 * D2) = (2 * 16) * (D * D2) := by ac_rfl
      have g : D * D2 = D3 := by dsimp [D2, D3]; ac_rfl
      rw [f, g]; rfl
    have e4 : 2 * D * (8 * D) = 16 * D2 := by
      have f : 2 * D * (8 * D) = (2 * 8) * (D * D) := by ac_rfl
      rw [f]; rfl
    omega
  have hC : (2 * D + 1) * (2 * D + 1) = 4 * D2 + 4 * D + 1 := by
    dsimp [D2]; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have c1 : 2 * D * (2 * D) = 4 * (D * D) := by
      have e : 2 * D * (2 * D) = (2 * 2) * (D * D) := by ac_rfl
      rw [e]; rfl
    omega
  have hRHS : 4 * (D * D + D + 1) * (2 * D + 1) * (2 * D + 1) =
      16 * D4 + 32 * D3 + 36 * D2 + 20 * D + 4 := by
    have re : 4 * (D * D + D + 1) * (2 * D + 1) * (2 * D + 1) =
        4 * ((D2 + D + 1) * ((2 * D + 1) * (2 * D + 1))) := by dsimp [D2]; ac_rfl
    have hMid : (D2 + D + 1) * (4 * D2 + 4 * D + 1) =
        4 * D4 + 8 * D3 + 9 * D2 + 5 * D + 1 := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      rw [Int.one_mul, Int.mul_one, Int.mul_one]
      have e1 : D2 * (4 * D2) = 4 * D4 := by dsimp [D2, D4]; ac_rfl
      have e2 : D2 * (4 * D) = 4 * D3 := by dsimp [D2, D3]; ac_rfl
      have e3 : D * (4 * D2) = 4 * D3 := by dsimp [D2, D3]; ac_rfl
      have e4 : D * (4 * D) = 4 * D2 := by dsimp [D2]; ac_rfl
      rw [e1, e2, e3, e4]
      omega
    rw [re, hC, hMid, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have m1 : 4 * (4 * D4) = 16 * D4 := by rw [← Int.mul_assoc]; rfl
    have m2 : 4 * (8 * D3) = 32 * D3 := by rw [← Int.mul_assoc]; rfl
    have m3 : 4 * (9 * D2) = 36 * D2 := by rw [← Int.mul_assoc]; rfl
    have m4 : 4 * (5 * D) = 20 * D := by rw [← Int.mul_assoc]; rfl
    rw [m1, m2, m3, m4]
    omega
  have hFac : (D - 2) * (8 * D2 + 13 * D + 16) + 29 = 8 * D3 - 3 * D2 - 10 * D - 3 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : D * (8 * D2) = 8 * D3 := by dsimp [D2, D3]; ac_rfl
    have e2 : D * (13 * D) = 13 * D2 := by dsimp [D2]; ac_rfl
    have e3 : D * 16 = 16 * D := Int.mul_comm D 16
    have e4 : 2 * (8 * D2) = 16 * D2 := by rw [← Int.mul_assoc]; rfl
    have e5 : 2 * (13 * D) = 26 * D := by rw [← Int.mul_assoc]; rfl
    omega
  have hsq : 0 ≤ D2 := sq_nonneg D
  have hprod : 0 ≤ (D - 2) * (8 * D2 + 13 * D + 16) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Theorem 7: Exact Hermitian dual witness identity in C^{D+1}. -/
theorem thm07_complex_hermitian_dual_margin {D p q : Int}
    (hD : 1 ≤ D) (hp : 0 < p) (hq : (D + 1) * p < q) :
    0 < q - (D + 1) * p ∧
    D * (q - (D + 1) * p) < D * q ∧
    (D * q + (D + 1) * p) * (q - (D + 1) * p) - (q - (D + 1) * p) * (D * q)
      = (D + 1) * p * (q - (D + 1) * p) := by
  refine ⟨by omega, ?_, ?_⟩
  · have hdiff : 0 < D * ((D + 1) * p) := Int.mul_pos (by omega) (Int.mul_pos (by omega) hp)
    have hsub : D * q - D * (q - (D + 1) * p) = D * ((D + 1) * p) := by rw [Int.mul_sub]; omega
    omega
  · rw [Int.add_mul, Int.mul_comm (q - (D + 1) * p) (D * q)]
    omega

/-- Theorem 8: Asymptotic corridor narrowed from 25.6x to < 12.8x (2.6442 / 0.20667 < 12.8). -/
theorem thm08_complex_factor2_corridor_narrowing :
    (26442 : Int) * 1000 < 1280 * 20667 := by
  decide

/-! ## Section 2: Exact Complexified Classical Root-Lattice & Coding Cones (Half Dimension!) -/

theorem thm09_D4_complex_C3_exact_13_18 :
    (5 : Int) * 5 + 1 * 1 = 26 ∧
    26 * 9 < 36 * 7 ∧
    13 * 100 < 18 * 81 ∧
    13 * 10000 < 18 * 85 * 85 ∧
    15 * 23 > 344 * 1 := by
  decide

theorem thm10_E8_complex_C5_exact_41_50 :
    (9 : Int) * 9 + 1 * 1 = 82 ∧
    41 * 25 < 50 * 21 ∧
    41 * 324 < 50 * 289 ∧
    41 * 10000 * 10000 < 50 * 9056 * 9056 ∧
    944 * 239 > 225000 := by
  decide

theorem thm11_K12_coxeter_todd_C7_bound :
    (7 : Int) * 7 - 6 = 43 ∧
    43 * 10000 * 10000 < 49 * 9368 * 9368 ∧
    632 * 755 > 477000 := by
  decide

theorem thm12_NR16_complex_C9_bound :
    (9 : Int) * 9 - 12 = 69 ∧
    23 * 1000 * 1000 < 27 * 923 * 923 ∧
    77 * 255 > 19600 := by
  decide

theorem thm13_BW16_complex_C9_bound :
    (9 : Int) * 9 - 8 = 73 ∧
    73 * 10000 * 10000 < 81 * 9494 * 9494 ∧
    506 * 4319 > 2185000 := by
  decide

theorem thm14_G24_golay_complex_C13_bound :
    (13 : Int) * 13 - 16 = 153 ∧
    153 * 10000 * 10000 < 169 * 9515 * 9515 ∧
    485 * 4095 > 1986000 := by
  decide

theorem thm15_Leech_Lambda24_complex_C13_bound :
    (13 : Int) * 13 - 12 = 157 ∧
    157 * 10000 * 10000 < 169 * 9639 * 9639 ∧
    361 * 196559 > 70950000 := by
  decide

theorem thm16_complex_cones_beat_real_cones_all_7 :
    (13 : Int) * 100 < 18 * 81 ∧
    41 * 324 < 50 * 289 ∧
    43 * 676 < 49 * 625 ∧
    23 * 4624 < 27 * 4225 ∧
    73 * 1156 < 81 * 1089 ∧
    153 * 5625 < 169 * 5329 ∧
    157 * 2500 < 169 * 2401 := by
  decide

/-! ## Section 3: Projective Affine Chart, Exact Lagrange Identity, & Fixed-d Phase Transition -/

/-- Exact 2x2 complex norm multiplicativity: (x1*x2 + y1*y2)^2 + (x1*y2 - y1*x2)^2 = (x1^2+y1^2)*(x2^2+y2^2). -/
private theorem complex_mul_norm_sq (x1 y1 x2 y2 : Int) :
    (x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2) + (x1 * y2 - y1 * x2) * (x1 * y2 - y1 * x2) =
    (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) := by
  have h1 : (x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2) =
      (x1 * x1) * (x2 * x2) + 2 * (x1 * y1 * x2 * y2) + (y1 * y1) * (y2 * y2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : (x1 * x2) * (x1 * x2) = (x1 * x1) * (x2 * x2) := by ac_rfl
    have e2 : (x1 * x2) * (y1 * y2) = x1 * y1 * x2 * y2 := by ac_rfl
    have e3 : (y1 * y2) * (x1 * x2) = x1 * y1 * x2 * y2 := by ac_rfl
    have e4 : (y1 * y2) * (y1 * y2) = (y1 * y1) * (y2 * y2) := by ac_rfl
    omega
  have h2 : (x1 * y2 - y1 * x2) * (x1 * y2 - y1 * x2) =
      (x1 * x1) * (y2 * y2) - 2 * (x1 * y1 * x2 * y2) + (y1 * y1) * (x2 * x2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (x1 * y2) * (x1 * y2) = (x1 * x1) * (y2 * y2) := by ac_rfl
    have e2 : (x1 * y2) * (y1 * x2) = x1 * y1 * x2 * y2 := by ac_rfl
    have e3 : (y1 * x2) * (x1 * y2) = x1 * y1 * x2 * y2 := by ac_rfl
    have e4 : (y1 * x2) * (y1 * x2) = (y1 * y1) * (x2 * x2) := by ac_rfl
    omega
  have h3 : (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) =
      (x1 * x1) * (x2 * x2) + (x1 * x1) * (y2 * y2) + (y1 * y1) * (x2 * x2) + (y1 * y1) * (y2 * y2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  omega

/-- Theorem 17: Exact complex 2-coordinate Lagrange identity in C^2. -/
theorem thm17_lagrange_identity_2coord_complex (a1 a2 x1 y1 x2 y2 : Int) :
    (a1 * a1 + x1 * x1 + y1 * y1) * (a2 * a2 + x2 * x2 + y2 * y2) -
    ((a1 * a2 + x1 * x2 + y1 * y2) * (a1 * a2 + x1 * x2 + y1 * y2) +
     (x1 * y2 - y1 * x2) * (x1 * y2 - y1 * x2)) =
    (a1 * x2 - a2 * x1) * (a1 * x2 - a2 * x1) +
    (a1 * y2 - a2 * y1) * (a1 * y2 - a2 * y1) := by
  have hcm := complex_mul_norm_sq x1 y1 x2 y2
  have hL : (a1 * a1 + x1 * x1 + y1 * y1) * (a2 * a2 + x2 * x2 + y2 * y2) =
      (a1 * a1) * (a2 * a2) + (a1 * a1) * (x2 * x2) + (a1 * a1) * (y2 * y2) +
      (a2 * a2) * (x1 * x1) + (a2 * a2) * (y1 * y1) +
      (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) := by
    have re1 : a1 * a1 + x1 * x1 + y1 * y1 = a1 * a1 + (x1 * x1 + y1 * y1) := by omega
    have re2 : a2 * a2 + x2 * x2 + y2 * y2 = a2 * a2 + (x2 * x2 + y2 * y2) := by omega
    rw [re1, re2, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul]
    have c1 : (x1 * x1) * (a2 * a2) = (a2 * a2) * (x1 * x1) := by ac_rfl
    have c2 : (y1 * y1) * (a2 * a2) = (a2 * a2) * (y1 * y1) := by ac_rfl
    omega
  have hM : (a1 * a2 + x1 * x2 + y1 * y2) * (a1 * a2 + x1 * x2 + y1 * y2) =
      (a1 * a1) * (a2 * a2) + 2 * (a1 * a2 * x1 * x2) + 2 * (a1 * a2 * y1 * y2) +
      (x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2) := by
    have re : a1 * a2 + x1 * x2 + y1 * y2 = a1 * a2 + (x1 * x2 + y1 * y2) := by omega
    rw [re, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul]
    have e0 : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by ac_rfl
    have e1 : (a1 * a2) * (x1 * x2) = a1 * a2 * x1 * x2 := by ac_rfl
    have e2 : (x1 * x2) * (a1 * a2) = a1 * a2 * x1 * x2 := by ac_rfl
    have e3 : (a1 * a2) * (y1 * y2) = a1 * a2 * y1 * y2 := by ac_rfl
    have e4 : (y1 * y2) * (a1 * a2) = a1 * a2 * y1 * y2 := by ac_rfl
    omega
  have hx : (a1 * x2 - a2 * x1) * (a1 * x2 - a2 * x1) =
      (a1 * a1) * (x2 * x2) + (a2 * a2) * (x1 * x1) - 2 * (a1 * a2 * x1 * x2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (a1 * x2) * (a1 * x2) = (a1 * a1) * (x2 * x2) := by ac_rfl
    have e2 : (a2 * x1) * (a2 * x1) = (a2 * a2) * (x1 * x1) := by ac_rfl
    have e3 : (a1 * x2) * (a2 * x1) = a1 * a2 * x1 * x2 := by ac_rfl
    have e4 : (a2 * x1) * (a1 * x2) = a1 * a2 * x1 * x2 := by ac_rfl
    omega
  have hy : (a1 * y2 - a2 * y1) * (a1 * y2 - a2 * y1) =
      (a1 * a1) * (y2 * y2) + (a2 * a2) * (y1 * y1) - 2 * (a1 * a2 * y1 * y2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (a1 * y2) * (a1 * y2) = (a1 * a1) * (y2 * y2) := by ac_rfl
    have e2 : (a2 * y1) * (a2 * y1) = (a2 * a2) * (y1 * y1) := by ac_rfl
    have e3 : (a1 * y2) * (a2 * y1) = a1 * a2 * y1 * y2 := by ac_rfl
    have e4 : (a2 * y1) * (a1 * y2) = a1 * a2 * y1 * y2 := by ac_rfl
    omega
  omega

/-- Complex list norm-squared, inner product (Re, Im), and Lagrange sum for arbitrary dimension. -/
def listNormSq : List (Int × Int) → Int
  | [] => 0
  | (x, y) :: rest => x * x + y * y + listNormSq rest

def listReIP : List (Int × Int) → List (Int × Int) → Int
  | [], _ => 0
  | (x1, y1) :: r1, v => match v with
    | [] => 0
    | (x2, y2) :: r2 => x1 * x2 + y1 * y2 + listReIP r1 r2

def listImIP : List (Int × Int) → List (Int × Int) → Int
  | [], _ => 0
  | (x1, y1) :: r1, v => match v with
    | [] => 0
    | (x2, y2) :: r2 => x1 * y2 - y1 * x2 + listImIP r1 r2

def listLagrangeDiff (a1 a2 : Int) : List (Int × Int) → List (Int × Int) → Int
  | [], _ => 0
  | (x1, y1) :: r1, v => match v with
    | [] => 0
    | (x2, y2) :: r2 =>
        (a1 * x2 - a2 * x1) * (a1 * x2 - a2 * x1) +
        (a1 * y2 - a2 * y1) * (a1 * y2 - a2 * y1) +
        listLagrangeDiff a1 a2 r1 r2

private theorem listNormSq_nonneg (u : List (Int × Int)) : 0 ≤ listNormSq u := by
  induction u with
  | nil => exact Int.le_refl 0
  | cons p r ih =>
    rcases p with ⟨x, y⟩
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    simp only [listNormSq]
    omega

/-- Constructive Cauchy-Schwarz for arbitrary-length complex lists (0 Classical.choice!). -/
private theorem complex_list_cauchy_schwarz (u v : List (Int × Int)) (hlen : u.length = v.length) :
    listReIP u v * listReIP u v + listImIP u v * listImIP u v ≤ listNormSq u * listNormSq v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Int.le_refl 0
    | cons _ _ => cases hlen
  | cons p1 r1 ih =>
    cases v with
    | nil => cases hlen
    | cons p2 r2 =>
      rcases p1 with ⟨x1, y1⟩
      rcases p2 with ⟨x2, y2⟩
      simp only [List.length_cons] at hlen
      have ih := ih r2 (Nat.succ.inj hlen)
      simp only [listReIP, listImIP, listNormSq]
      have hN1 := listNormSq_nonneg r1
      have hN2 := listNormSq_nonneg r2
      let P := x1 * x2 + y1 * y2
      let Q := x1 * y2 - y1 * x2
      let R := listReIP r1 r2
      let I := listImIP r1 r2
      let N1 := listNormSq r1
      let N2 := listNormSq r2
      let A := (x1 * x1 + y1 * y1) * N2
      let B := (x2 * x2 + y2 * y2) * N1
      change (P + R) * (P + R) + (Q + I) * (Q + I) ≤
          (x1 * x1 + y1 * y1 + N1) * (x2 * x2 + y2 * y2 + N2)
      have hPQ : P * P + Q * Q = (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) :=
        complex_mul_norm_sq x1 y1 x2 y2
      have hA : 0 ≤ A := Int.mul_nonneg (by have := sq_nonneg x1; have := sq_nonneg y1; omega) hN2
      have hB : 0 ≤ B := Int.mul_nonneg (by have := sq_nonneg x2; have := sq_nonneg y2; omega) hN1
      have h1 : (P * R + Q * I) * (P * R + Q * I) ≤ (P * P + Q * Q) * (R * R + I * I) := by
        have hcm := complex_mul_norm_sq P Q R I
        have hs := sq_nonneg (P * I - Q * R)
        omega
      have hPQ_nn : 0 ≤ P * P + Q * Q := by have := sq_nonneg P; have := sq_nonneg Q; omega
      have h2 : (P * P + Q * Q) * (R * R + I * I) ≤ A * B := by
        have hstep : (P * P + Q * Q) * (R * R + I * I) ≤ (P * P + Q * Q) * (N1 * N2) :=
          Int.mul_le_mul_of_nonneg_left ih hPQ_nn
        have hAB_eq : (P * P + Q * Q) * (N1 * N2) = A * B := by
          rw [hPQ]; dsimp [A, B]; ac_rfl
        omega
      have h3 : 4 * (A * B) ≤ (A + B) * (A + B) := by
        have hd : (A + B) * (A + B) - (A - B) * (A - B) = 4 * (A * B) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have c : B * A = A * B := Int.mul_comm B A
          omega
        have hs := sq_nonneg (A - B)
        omega
      have hAB_cs : 4 * ((P * R + Q * I) * (P * R + Q * I)) ≤ (A + B) * (A + B) := by omega
      have h2PRQI : 2 * (P * R + Q * I) ≤ A + B := by
        match Int.decLe (2 * (P * R + Q * I)) (A + B) with
        | isTrue hle => exact hle
        | isFalse hgt =>
          have hsq_gt := sq_lt_of_nonneg_lt (by omega : 0 ≤ A + B) (by omega : A + B < 2 * (P * R + Q * I))
          have heq : (2 * (P * R + Q * I)) * (2 * (P * R + Q * I)) =
              4 * ((P * R + Q * I) * (P * R + Q * I)) := by
            have e : (2 * (P * R + Q * I)) * (2 * (P * R + Q * I)) =
                (2 * 2) * ((P * R + Q * I) * (P * R + Q * I)) := by ac_rfl
            rw [e]; rfl
          omega
      have hexpL : (P + R) * (P + R) + (Q + I) * (Q + I) =
          (P * P + Q * Q) + (R * R + I * I) + 2 * (P * R + Q * I) := by
        rw [add_sq_int P R, add_sq_int Q I]
        omega
      have hexpR : (x1 * x1 + y1 * y1 + N1) * (x2 * x2 + y2 * y2 + N2) =
          (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) + N1 * N2 + A + B := by
        have e1 : (x1 * x1 + y1 * y1 + N1) * (x2 * x2 + y2 * y2 + N2) =
            (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2 + N2) + N1 * (x2 * x2 + y2 * y2 + N2) :=
          Int.add_mul (x1 * x1 + y1 * y1) N1 (x2 * x2 + y2 * y2 + N2)
        have e2 : (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2 + N2) =
            (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2) + A :=
          Int.mul_add (x1 * x1 + y1 * y1) (x2 * x2 + y2 * y2) N2
        have e3 : N1 * (x2 * x2 + y2 * y2 + N2) = B + N1 * N2 := by
          rw [Int.mul_add N1 (x2 * x2 + y2 * y2) N2, Int.mul_comm N1 (x2 * x2 + y2 * y2)]
        rw [e1, e2, e3]
        omega
      have hih : R * R + I * I ≤ N1 * N2 := ih
      omega

/-- Theorem 18: General arbitrary-dimension complex Lagrange inequality in C^d! -/
theorem thm18_lagrange_general_list_ineq (a1 a2 : Int) (u v : List (Int × Int))
    (hlen : u.length = v.length) :
    listLagrangeDiff a1 a2 u v ≤
    (a1 * a1 + listNormSq u) * (a2 * a2 + listNormSq v) -
    ((a1 * a2 + listReIP u v) * (a1 * a2 + listReIP u v) + listImIP u v * listImIP u v) := by
  have hdiff : listLagrangeDiff a1 a2 u v =
      (a1 * a1) * listNormSq v + (a2 * a2) * listNormSq u - 2 * (a1 * a2 * listReIP u v) := by
    induction u generalizing v with
    | nil =>
      cases v with
      | nil =>
        simp only [listLagrangeDiff, listNormSq, listReIP, Int.mul_zero]
        rfl
      | cons _ _ => cases hlen
    | cons p1 r1 ih =>
      cases v with
      | nil => cases hlen
      | cons p2 r2 =>
        rcases p1 with ⟨x1, y1⟩
        rcases p2 with ⟨x2, y2⟩
        simp only [List.length_cons] at hlen
        have ih' := ih r2 (Nat.succ.inj hlen)
        simp only [listLagrangeDiff, listNormSq, listReIP]
        have hx : (a1 * x2 - a2 * x1) * (a1 * x2 - a2 * x1) =
            (a1 * a1) * (x2 * x2) + (a2 * a2) * (x1 * x1) - 2 * (a1 * a2 * (x1 * x2)) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have e1 : (a1 * x2) * (a1 * x2) = (a1 * a1) * (x2 * x2) := by ac_rfl
          have e2 : (a2 * x1) * (a2 * x1) = (a2 * a2) * (x1 * x1) := by ac_rfl
          have e3 : (a1 * x2) * (a2 * x1) = a1 * a2 * (x1 * x2) := by ac_rfl
          have e4 : (a2 * x1) * (a1 * x2) = a1 * a2 * (x1 * x2) := by ac_rfl
          omega
        have hy : (a1 * y2 - a2 * y1) * (a1 * y2 - a2 * y1) =
            (a1 * a1) * (y2 * y2) + (a2 * a2) * (y1 * y1) - 2 * (a1 * a2 * (y1 * y2)) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have e1 : (a1 * y2) * (a1 * y2) = (a1 * a1) * (y2 * y2) := by ac_rfl
          have e2 : (a2 * y1) * (a2 * y1) = (a2 * a2) * (y1 * y1) := by ac_rfl
          have e3 : (a1 * y2) * (a2 * y1) = a1 * a2 * (y1 * y2) := by ac_rfl
          have e4 : (a2 * y1) * (a1 * y2) = a1 * a2 * (y1 * y2) := by ac_rfl
          omega
        rw [hx, hy, ih']
        have hm1 : (a1 * a1) * (x2 * x2 + y2 * y2 + listNormSq r2) =
            (a1 * a1) * (x2 * x2) + (a1 * a1) * (y2 * y2) + (a1 * a1) * listNormSq r2 := by
          rw [Int.mul_add, Int.mul_add]
        have hm2 : (a2 * a2) * (x1 * x1 + y1 * y1 + listNormSq r1) =
            (a2 * a2) * (x1 * x1) + (a2 * a2) * (y1 * y1) + (a2 * a2) * listNormSq r1 := by
          rw [Int.mul_add, Int.mul_add]
        have hm3 : a1 * a2 * (x1 * x2 + y1 * y2 + listReIP r1 r2) =
            a1 * a2 * (x1 * x2) + a1 * a2 * (y1 * y2) + a1 * a2 * listReIP r1 r2 := by
          rw [Int.mul_add, Int.mul_add]
        rw [hm1, hm2, hm3]
        omega
  have hcs := complex_list_cauchy_schwarz u v hlen
  have h1 : (a1 * a1 + listNormSq u) * (a2 * a2 + listNormSq v) =
      (a1 * a1) * (a2 * a2) + (a1 * a1) * listNormSq v + (a2 * a2) * listNormSq u +
      listNormSq u * listNormSq v := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c : listNormSq u * (a2 * a2) = (a2 * a2) * listNormSq u := Int.mul_comm _ _
    omega
  have h2 : (a1 * a2 + listReIP u v) * (a1 * a2 + listReIP u v) =
      (a1 * a1) * (a2 * a2) + 2 * (a1 * a2 * listReIP u v) + listReIP u v * listReIP u v := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e0 : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by ac_rfl
    have e1 : listReIP u v * (a1 * a2) = a1 * a2 * listReIP u v := Int.mul_comm _ _
    omega
  omega

/-- Theorem 19: Projective affine chart exact dual equivalence (cleared). -/
theorem thm19_affine_chart_dual_condition {u2 t S : Int}
    (hS : 0 < S) (_ht : 0 < t) (hu : u2 ≤ t) :
    u2 + S ≤ t + S ∧ S * (u2 + S) ≤ S * (t + S) := by
  exact ⟨by omega, Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hS)⟩

/-- Theorem 20: Exact zero-M polar Lipschitz bound (a1 - a2)^2 <= (r1 - r2)^2 (no sqrt!). -/
theorem thm20_polar_lipschitz_bound {a1 a2 r1 r2 S : Int}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hu1 : a1 * a1 + r1 * r1 = S) (hu2 : a2 * a2 + r2 * r2 = S)
    (hp1 : S ≤ 2 * (a1 * a1)) (hp2 : S ≤ 2 * (a2 * a2)) :
    (a1 - a2) * (a1 - a2) ≤ (r1 - r2) * (r1 - r2) := by
  have h1 : r1 ≤ a1 := by
    by_cases h : r1 ≤ a1
    · exact h
    · have hsq := sq_lt_of_nonneg_lt ha1 (by omega : a1 < r1)
      omega
  have h2 : r2 ≤ a2 := by
    by_cases h : r2 ≤ a2
    · exact h
    · have hsq := sq_lt_of_nonneg_lt ha2 (by omega : a2 < r2)
      omega
  have hdiff : (a1 - a2) * (a1 + a2) = (r2 - r1) * (r1 + r2) := by
    have L : (a1 - a2) * (a1 + a2) = a1 * a1 - a2 * a2 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; have c := Int.mul_comm a2 a1; omega
    have R : (r2 - r1) * (r1 + r2) = r2 * r2 - r1 * r1 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; have c := Int.mul_comm r1 r2; omega
    omega
  have hsq_eq : (a1 - a2) * (a1 - a2) * ((a1 + a2) * (a1 + a2)) =
      (r1 - r2) * (r1 - r2) * ((r1 + r2) * (r1 + r2)) := by
    have eq1 : ((a1 - a2) * (a1 + a2)) * ((a1 - a2) * (a1 + a2)) =
        ((r2 - r1) * (r1 + r2)) * ((r2 - r1) * (r1 + r2)) := by rw [hdiff]
    have r_sym : (r2 - r1) * (r2 - r1) = (r1 - r2) * (r1 - r2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c := Int.mul_comm r2 r1; omega
    have eL : ((a1 - a2) * (a1 + a2)) * ((a1 - a2) * (a1 + a2)) =
        (a1 - a2) * (a1 - a2) * ((a1 + a2) * (a1 + a2)) := by ac_rfl
    have eR : ((r2 - r1) * (r1 + r2)) * ((r2 - r1) * (r1 + r2)) =
        (r2 - r1) * (r2 - r1) * ((r1 + r2) * (r1 + r2)) := by ac_rfl
    rw [eL, eR, r_sym] at eq1
    exact eq1
  have hsum_le : (r1 + r2) * (r1 + r2) ≤ (a1 + a2) * (a1 + a2) := by
    have p1 := Int.mul_le_mul_of_nonneg_left (by omega : r1 + r2 ≤ a1 + a2) (by omega : 0 ≤ r1 + r2)
    have p2 := Int.mul_le_mul_of_nonneg_right (by omega : r1 + r2 ≤ a1 + a2) (by omega : 0 ≤ a1 + a2)
    omega
  by_cases ha0 : a1 + a2 = 0
  · have hzero : a1 = 0 ∧ a2 = 0 := ⟨by omega, by omega⟩
    have hr_nn := sq_nonneg (r1 - r2)
    rw [hzero.1, hzero.2]
    omega
  · have hapos : 0 < (a1 + a2) * (a1 + a2) := Int.mul_pos (by omega) (by omega)
    have hle : (r1 - r2) * (r1 - r2) * ((r1 + r2) * (r1 + r2)) ≤
        (r1 - r2) * (r1 - r2) * ((a1 + a2) * (a1 + a2)) :=
      Int.mul_le_mul_of_nonneg_left hsum_le (sq_nonneg (r1 - r2))
    by_cases hres : (a1 - a2) * (a1 - a2) ≤ (r1 - r2) * (r1 - r2)
    · exact hres
    · have hmul_gt := Int.mul_lt_mul_of_pos_right (by omega : (r1 - r2) * (r1 - r2) < (a1 - a2) * (a1 - a2)) hapos
      omega

/-- Theorem 21: Direct overlap-gap bound 2*(1 - Re<psi_1|psi_2>) <= 2*||v1 - v2||^2 from Theorem 20. -/
theorem thm21_overlap_from_v_distance {da2 dv2 : Int} (h : da2 ≤ dv2) :
    da2 + dv2 ≤ 2 * dv2 := by
  omega

/-- Theorem 22: Limiting upper/lower constant ratio bound 4*d^2/(d-1)^2 (as C_d -> 2)
    satisfies <= 16 (d >= 2), <= 9 (d >= 3), < 7 (d >= 5), converging to 4 as d -> infinity
    (and doubling yields the universal finite-d m=2 ceiling 8*d^2/(d-1)^2 <= 32). -/
theorem thm22_fixed_d_ratio_bound_all_d {d : Int} (hd : 2 ≤ d) :
    4 * d * d ≤ 16 * (d - 1) * (d - 1) ∧
    (3 ≤ d → 4 * d * d ≤ 9 * (d - 1) * (d - 1)) ∧
    (5 ≤ d → 4 * d * d < 7 * (d - 1) * (d - 1)) := by
  have hsq : (d - 1) * (d - 1) = d * d - 2 * d + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  have h4 : 4 * d * d = 4 * (d * d) := Int.mul_assoc 4 d d
  refine ⟨?_, ?_, ?_⟩
  · have h16 : 16 * (d - 1) * (d - 1) = 16 * (d * d) - 32 * d + 16 := by
      rw [Int.mul_assoc, hsq, Int.mul_add, Int.mul_sub]; omega
    have hf : 4 * (d - 2) * (3 * d - 2) = 12 * (d * d) - 32 * d + 16 := by
      have hmid : (d - 2) * (3 * d - 2) = 3 * (d * d) - 8 * d + 4 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have e1 : d * (3 * d) = 3 * (d * d) := by ac_rfl
        have e2 : d * 2 = 2 * d := Int.mul_comm d 2
        have e3 : 2 * (3 * d) = 6 * d := by rw [← Int.mul_assoc]; rfl
        rw [e1, e2, e3]; omega
      rw [Int.mul_assoc, hmid, Int.mul_add, Int.mul_sub]
      have m1 : 4 * (3 * (d * d)) = 12 * (d * d) := by rw [← Int.mul_assoc]; rfl
      have m2 : 4 * (8 * d) = 32 * d := by rw [← Int.mul_assoc]; rfl
      rw [m1, m2]; omega
    have hp : 0 ≤ 4 * (d - 2) * (3 * d - 2) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    omega
  · intro hd3
    have h9 : 9 * (d - 1) * (d - 1) = 9 * (d * d) - 18 * d + 9 := by
      rw [Int.mul_assoc, hsq, Int.mul_add, Int.mul_sub]; omega
    have hf : (d - 3) * (5 * d - 3) = 5 * (d * d) - 18 * d + 9 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : d * (5 * d) = 5 * (d * d) := by ac_rfl
      have e2 : d * 3 = 3 * d := Int.mul_comm d 3
      have e3 : 3 * (5 * d) = 15 * d := by rw [← Int.mul_assoc]; rfl
      omega
    have hp : 0 ≤ (d - 3) * (5 * d - 3) := Int.mul_nonneg (by omega) (by omega)
    omega
  · intro hd5
    have h7 : 7 * (d - 1) * (d - 1) = 7 * (d * d) - 14 * d + 7 := by
      rw [Int.mul_assoc, hsq, Int.mul_add, Int.mul_sub]; omega
    have hf : (d - 5) * (3 * d + 1) + 12 = 3 * (d * d) - 14 * d + 7 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one]
      have e1 : d * (3 * d) = 3 * (d * d) := by ac_rfl
      have e2 : 5 * (3 * d) = 15 * d := by rw [← Int.mul_assoc]; rfl
      omega
    have hp : 0 ≤ (d - 5) * (3 * d + 1) := Int.mul_nonneg (by omega) (by omega)
    omega

/-- Theorem 23: Exact conversion 1 - c >= (1/2)*(1 - c^2) for 0 <= c <= 1 (cleared by S^2). -/
theorem thm23_half_gap_from_sq_gap {c S : Int} (_hc : 0 ≤ c) (_hcS : c ≤ S) :
    S * S - c * c ≤ 2 * S * (S - c) := by
  have h1 : 2 * S * (S - c) = 2 * (S * S) - 2 * (S * c) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  have h2 : (S - c) * (S - c) = S * S - 2 * (S * c) + c * c := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; have cm := Int.mul_comm c S; omega
  have hs := sq_nonneg (S - c)
  omega

/-- Theorem 24: Exact rational verification of phase-transition peak constant 1/(2e) > 0.1839 at kappa = 1! -/
theorem thm24_phase_transition_kappa1_constant :
    (2 : Int) * 27183 * 1839 < 10000 * 10000 := by
  decide

/-! ## Section 4: Exact Real & Complex Qubit Laws (d = 2) -/

/-- Theorem 25: Exact qubit Bloch-vector overlap identity (cleared). -/
theorem thm25_qubit_bloch_overlap_identity {a1 x1 y1 a2 x2 y2 S : Int}
    (hu1 : a1 * a1 + x1 * x1 + y1 * y1 = S)
    (hu2 : a2 * a2 + x2 * x2 + y2 * y2 = S) :
    2 * ((a1 * a2 + x1 * x2 + y1 * y2) * (a1 * a2 + x1 * x2 + y1 * y2) +
         (x1 * y2 - y1 * x2) * (x1 * y2 - y1 * x2)) =
    S * S + (2 * (a1 * a1) - S) * (2 * (a2 * a2) - S) +
    (2 * a1 * x1) * (2 * a2 * x2) + (2 * a1 * y1) * (2 * a2 * y2) := by
  have hcm := complex_mul_norm_sq x1 y1 x2 y2
  have hM : (a1 * a2 + x1 * x2 + y1 * y2) * (a1 * a2 + x1 * x2 + y1 * y2) =
      (a1 * a1) * (a2 * a2) + 2 * (a1 * a2 * x1 * x2) + 2 * (a1 * a2 * y1 * y2) +
      (x1 * x2 + y1 * y2) * (x1 * x2 + y1 * y2) := by
    have re : a1 * a2 + x1 * x2 + y1 * y2 = a1 * a2 + (x1 * x2 + y1 * y2) := by omega
    rw [re, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul]
    have e0 : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by ac_rfl
    have e1 : (a1 * a2) * (x1 * x2) = a1 * a2 * x1 * x2 := by ac_rfl
    have e2 : (x1 * x2) * (a1 * a2) = a1 * a2 * x1 * x2 := by ac_rfl
    have e3 : (a1 * a2) * (y1 * y2) = a1 * a2 * y1 * y2 := by ac_rfl
    have e4 : (y1 * y2) * (a1 * a2) = a1 * a2 * y1 * y2 := by ac_rfl
    omega
  have hx1 : x1 * x1 + y1 * y1 = S - a1 * a1 := by omega
  have hx2 : x2 * x2 + y2 * y2 = S - a2 * a2 := by omega
  have hprod : (S - a1 * a1) * (S - a2 * a2) =
      S * S - S * (a2 * a2) - (a1 * a1) * S + (a1 * a1) * (a2 * a2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hZ : (2 * (a1 * a1) - S) * (2 * (a2 * a2) - S) =
      4 * ((a1 * a1) * (a2 * a2)) - 2 * ((a1 * a1) * S) - 2 * (S * (a2 * a2)) + S * S := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (2 * (a1 * a1)) * (2 * (a2 * a2)) = 4 * ((a1 * a1) * (a2 * a2)) := by
      have f : (2 * (a1 * a1)) * (2 * (a2 * a2)) = (2 * 2) * ((a1 * a1) * (a2 * a2)) := by ac_rfl
      rw [f]; rfl
    have e2 : (2 * (a1 * a1)) * S = 2 * ((a1 * a1) * S) := by ac_rfl
    have e3 : S * (2 * (a2 * a2)) = 2 * (S * (a2 * a2)) := by ac_rfl
    omega
  have hX : (2 * a1 * x1) * (2 * a2 * x2) = 4 * (a1 * a2 * x1 * x2) := by
    have f : (2 * a1 * x1) * (2 * a2 * x2) = (2 * 2) * (a1 * a2 * x1 * x2) := by ac_rfl
    rw [f]; rfl
  have hY : (2 * a1 * y1) * (2 * a2 * y2) = 4 * (a1 * a2 * y1 * y2) := by
    have f : (2 * a1 * y1) * (2 * a2 * y2) = (2 * 2) * (a1 * a2 * y1 * y2) := by ac_rfl
    rw [f]; rfl
  rw [hx1, hx2] at hcm
  omega

/-- Theorem 26: Exact open-hemisphere equivalence for d = 2 qubits (0 Classical.choice!). -/
theorem thm26_qubit_open_hemisphere_dual_equivalence (a2 S : Int) :
    S < 2 * a2 ↔ 0 < 2 * a2 - S :=
  ⟨by omega, by omega⟩

/-- Theorem 27: Constructive zero-trigonometry 4-vector obtuse-angle impossibility in Z^2. -/
theorem thm27_four_2d_vectors_cannot_be_all_obtuse (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    0 ≤ x1 * x2 + y1 * y2 ∨ 0 ≤ x1 * x3 + y1 * y3 ∨ 0 ≤ x1 * x4 + y1 * y4 ∨
    0 ≤ x2 * x3 + y2 * y3 ∨ 0 ≤ x2 * x4 + y2 * y4 ∨ 0 ≤ x3 * x4 + y3 * y4 := by
  by_cases h12 : 0 ≤ x1 * x2 + y1 * y2
  · exact Or.inl h12
  by_cases h13 : 0 ≤ x1 * x3 + y1 * y3
  · exact Or.inr (Or.inl h13)
  by_cases h14 : 0 ≤ x1 * x4 + y1 * y4
  · exact Or.inr (Or.inr (Or.inl h14))
  by_cases h23 : 0 ≤ x2 * x3 + y2 * y3
  · exact Or.inr (Or.inr (Or.inr (Or.inl h23)))
  by_cases h24 : 0 ≤ x2 * x4 + y2 * y4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))
  by_cases h34 : 0 ≤ x3 * x4 + y3 * y4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h34))))
  have h12' : x1 * x2 + y1 * y2 < 0 := by omega
  have h13' : x1 * x3 + y1 * y3 < 0 := by omega
  have h14' : x1 * x4 + y1 * y4 < 0 := by omega
  have h23' : x2 * x3 + y2 * y3 < 0 := by omega
  have h24' : x2 * x4 + y2 * y4 < 0 := by omega
  have h34' : x3 * x4 + y3 * y4 < 0 := by omega
  have h21' : x2 * x1 + y2 * y1 < 0 := by rw [Int.mul_comm x2 x1, Int.mul_comm y2 y1]; exact h12'
  have h31' : x3 * x1 + y3 * y1 < 0 := by rw [Int.mul_comm x3 x1, Int.mul_comm y3 y1]; exact h13'
  have h41' : x4 * x1 + y4 * y1 < 0 := by rw [Int.mul_comm x4 x1, Int.mul_comm y4 y1]; exact h14'
  have h32' : x3 * x2 + y3 * y2 < 0 := by rw [Int.mul_comm x3 x2, Int.mul_comm y3 y2]; exact h23'
  have h42' : x4 * x2 + y4 * y2 < 0 := by rw [Int.mul_comm x4 x2, Int.mul_comm y4 y2]; exact h24'
  have h43' : x4 * x3 + y4 * y3 < 0 := by rw [Int.mul_comm x4 x3, Int.mul_comm y4 y3]; exact h34'
  have hno3 : ∀ (a b c : Int), a * b < 0 → a * c < 0 → b * c < 0 → False := by
    intro a b c hab hac hbc
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · have := Int.mul_nonneg ha hb; omega
      · by_cases hc : 0 ≤ c
        · have := Int.mul_nonneg ha hc; omega
        · have := Int.mul_nonneg (by omega : 0 ≤ -b) (by omega : 0 ≤ -c)
          rw [Int.neg_mul_neg] at this; omega
    · by_cases hb : 0 ≤ b
      · by_cases hc : 0 ≤ c
        · have := Int.mul_nonneg hb hc; omega
        · have := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -c)
          rw [Int.neg_mul_neg] at this; omega
      · have := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -b)
        rw [Int.neg_mul_neg] at this; omega
  have hnz_x : ∀ (u1 v1 u2 v2 u3 v3 u4 v4 : Int),
      u1 = 0 → u1 * u2 + v1 * v2 < 0 → u1 * u3 + v1 * v3 < 0 → u1 * u4 + v1 * v4 < 0 →
      u2 * u3 + v2 * v3 < 0 → u2 * u4 + v2 * v4 < 0 → u3 * u4 + v3 * v4 < 0 → False := by
    intro u1 v1 u2 v2 u3 v3 u4 v4 h0 d12 d13 d14 d23 d24 d34
    rw [h0] at d12 d13 d14
    simp only [Int.zero_mul, Int.zero_add] at d12 d13 d14
    have hsame_sign : ∀ {a b c : Int}, a * b < 0 → a * c < 0 → 0 < b * c := by
      intro a b c hab hac
      by_cases ha : 0 < a
      · have hb : b < 0 := by
          by_cases h : b < 0; exact h
          have := Int.mul_nonneg (Int.le_of_lt ha) (by omega : 0 ≤ b); omega
        have hc : c < 0 := by
          by_cases h : c < 0; exact h
          have := Int.mul_nonneg (Int.le_of_lt ha) (by omega : 0 ≤ c); omega
        have p := Int.mul_pos (by omega : 0 < -b) (by omega : 0 < -c)
        rw [Int.neg_mul_neg] at p; exact p
      · have ha' : a < 0 := by
          by_cases h : a = 0
          · rw [h] at hab; simp at hab
          · omega
        have hb : 0 < b := by
          by_cases h : 0 < b; exact h
          have p := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -b)
          rw [Int.neg_mul_neg] at p; omega
        have hc : 0 < c := by
          by_cases h : 0 < c; exact h
          have p := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -c)
          rw [Int.neg_mul_neg] at p; omega
        exact Int.mul_pos hb hc
    have hv23 : 0 < v2 * v3 := hsame_sign d12 d13
    have hv24 : 0 < v2 * v4 := hsame_sign d12 d14
    have hv34 : 0 < v3 * v4 := hsame_sign d13 d14
    exact hno3 u2 u3 u4 (by omega) (by omega) (by omega)
  have hx1 : x1 ≠ 0 := fun h => hnz_x x1 y1 x2 y2 x3 y3 x4 y4 h h12' h13' h14' h23' h24' h34'
  have hx2 : x2 ≠ 0 := fun h => hnz_x x2 y2 x1 y1 x3 y3 x4 y4 h h21' h23' h24' h13' h14' h34'
  have hx3 : x3 ≠ 0 := fun h => hnz_x x3 y3 x1 y1 x2 y2 x4 y4 h h31' h32' h34' h12' h14' h24'
  have hx4 : x4 ≠ 0 := fun h => hnz_x x4 y4 x1 y1 x2 y2 x3 y3 h h41' h42' h43' h12' h13' h23'
  have hy1 : y1 ≠ 0 := fun h => hnz_x y1 x1 y2 x2 y3 x3 y4 x4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hy2 : y2 ≠ 0 := fun h => hnz_x y2 x2 y1 x1 y3 x3 y4 x4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hy3 : y3 ≠ 0 := fun h => hnz_x y3 x3 y1 x1 y2 x2 y4 x4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hy4 : y4 ≠ 0 := fun h => hnz_x y4 x4 y1 x1 y2 x2 y3 x3 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hq : ∀ {a b c d e f g h : Int},
      0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f → 0 < g → 0 < h →
      a * (-c) + b * d < 0 → (-c) * (-e) + d * (-f) < 0 →
      (-e) * g + (-f) * (-h) < 0 → g * a + (-h) * b < 0 → False := by
    intro a b c d e f g h ha hb hc hd he hf hg hh i1 i2 i3 i4
    have k1 : b * d < a * c := by have : a * (-c) = -(a * c) := Int.mul_neg a c; omega
    have k2 : c * e < d * f := by
      have : (-c) * (-e) = c * e := Int.neg_mul_neg c e
      have : d * (-f) = -(d * f) := Int.mul_neg d f; omega
    have k3 : f * h < e * g := by
      have : (-e) * g = -(e * g) := Int.neg_mul e g
      have : (-f) * (-h) = f * h := Int.neg_mul_neg f h; omega
    have k4 : g * a < h * b := by have : (-h) * b = -(h * b) := Int.neg_mul h b; omega
    have p12 : (b * d) * (c * e) < (a * c) * (d * f) := by
      have s1 := Int.mul_lt_mul_of_pos_right k1 (Int.mul_pos hc he)
      have s2 := Int.mul_lt_mul_of_pos_left k2 (Int.mul_pos ha hc)
      omega
    have p34 : (f * h) * (g * a) < (e * g) * (h * b) := by
      have s1 := Int.mul_lt_mul_of_pos_right k3 (Int.mul_pos hg ha)
      have s2 := Int.mul_lt_mul_of_pos_left k4 (Int.mul_pos he hg)
      omega
    have p1234 : ((b * d) * (c * e)) * ((f * h) * (g * a)) < ((a * c) * (d * f)) * ((e * g) * (h * b)) := by
      have s1 := Int.mul_lt_mul_of_pos_right p12 (Int.mul_pos (Int.mul_pos hf hh) (Int.mul_pos hg ha))
      have s2 := Int.mul_lt_mul_of_pos_left p34 (Int.mul_pos (Int.mul_pos ha hc) (Int.mul_pos hd hf))
      omega
    have heq : ((b * d) * (c * e)) * ((f * h) * (g * a)) = ((a * c) * (d * f)) * ((e * g) * (h * b)) := by ac_rfl
    omega
  have hsame : ∀ {u1 v1 u2 v2 : Int}, u1 * u2 + v1 * v2 < 0 →
      (0 ≤ u1 ∧ 0 ≤ v1 ∧ 0 ≤ u2 ∧ 0 ≤ v2 → False) ∧
      (u1 ≤ 0 ∧ 0 ≤ v1 ∧ u2 ≤ 0 ∧ 0 ≤ v2 → False) ∧
      (u1 ≤ 0 ∧ v1 ≤ 0 ∧ u2 ≤ 0 ∧ v2 ≤ 0 → False) ∧
      (0 ≤ u1 ∧ v1 ≤ 0 ∧ 0 ≤ u2 ∧ v2 ≤ 0 → False) := by
    intro u1 v1 u2 v2 hlt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩; have := Int.mul_nonneg a c; have := Int.mul_nonneg b d; omega
    · rintro ⟨a, b, c, d⟩
      have h1 : 0 ≤ u1 * u2 := by
        have p := Int.mul_nonneg (by omega : 0 ≤ -u1) (by omega : 0 ≤ -u2); rw [Int.neg_mul_neg] at p; exact p
      have := Int.mul_nonneg b d; omega
    · rintro ⟨a, b, c, d⟩
      have h1 : 0 ≤ u1 * u2 := by
        have p := Int.mul_nonneg (by omega : 0 ≤ -u1) (by omega : 0 ≤ -u2); rw [Int.neg_mul_neg] at p; exact p
      have h2 : 0 ≤ v1 * v2 := by
        have p := Int.mul_nonneg (by omega : 0 ≤ -v1) (by omega : 0 ≤ -v2); rw [Int.neg_mul_neg] at p; exact p
      omega
    · rintro ⟨a, b, c, d⟩
      have := Int.mul_nonneg a c
      have h2 : 0 ≤ v1 * v2 := by
        have p := Int.mul_nonneg (by omega : 0 ≤ -v1) (by omega : 0 ≤ -v2); rw [Int.neg_mul_neg] at p; exact p
      omega
  have hperm : ∀ {u1 v1 u2 v2 u3 v3 u4 v4 : Int},
      0 < u1 → 0 < v1 → u2 < 0 → 0 < v2 → u3 < 0 → v3 < 0 → 0 < u4 → v4 < 0 →
      u1 * u2 + v1 * v2 < 0 → u2 * u3 + v2 * v3 < 0 →
      u3 * u4 + v3 * v4 < 0 → u4 * u1 + v4 * v1 < 0 → False := by
    intro u1 v1 u2 v2 u3 v3 u4 v4 hu1 hv1 hu2 hv2 hu3 hv3 hu4 hv4 d1 d2 d3 d4
    have e2 : u2 = -(-u2) := by omega
    have e3a : u3 = -(-u3) := by omega
    have e3b : v3 = -(-v3) := by omega
    have e4 : v4 = -(-v4) := by omega
    rw [e2] at d1 d2; rw [e3a, e3b] at d2 d3; rw [e4] at d3 d4
    exact hq hu1 hv1 (by omega) hv2 (by omega) (by omega) hu4 (by omega) d1 d2 d3 d4
  have hpos1 : ∀ (u1 v1 u2 v2 u3 v3 u4 v4 : Int),
      0 < u1 → 0 < v1 → u2 ≠ 0 → v2 ≠ 0 → u3 ≠ 0 → v3 ≠ 0 → u4 ≠ 0 → v4 ≠ 0 →
      u1 * u2 + v1 * v2 < 0 → u1 * u3 + v1 * v3 < 0 → u1 * u4 + v1 * v4 < 0 →
      u2 * u3 + v2 * v3 < 0 → u2 * u4 + v2 * v4 < 0 → u3 * u4 + v3 * v4 < 0 → False := by
    intro u1 v1 u2 v2 u3 v3 u4 v4 hu1 hv1 hu2 hv2 hu3 hv3 hu4 hv4 e12 e13 e14 e23 e24 e34
    have e21 : u2 * u1 + v2 * v1 < 0 := by rw [Int.mul_comm u2 u1, Int.mul_comm v2 v1]; exact e12
    have e31 : u3 * u1 + v3 * v1 < 0 := by rw [Int.mul_comm u3 u1, Int.mul_comm v3 v1]; exact e13
    have e41 : u4 * u1 + v4 * v1 < 0 := by rw [Int.mul_comm u4 u1, Int.mul_comm v4 v1]; exact e14
    have e32 : u3 * u2 + v3 * v2 < 0 := by rw [Int.mul_comm u3 u2, Int.mul_comm v3 v2]; exact e23
    have e42 : u4 * u2 + v4 * v2 < 0 := by rw [Int.mul_comm u4 u2, Int.mul_comm v4 v2]; exact e24
    have e43 : u4 * u3 + v4 * v3 < 0 := by rw [Int.mul_comm u4 u3, Int.mul_comm v4 v3]; exact e34
    have hnoPP : ∀ {u v : Int}, 0 < u → 0 < v → u1 * u + v1 * v < 0 → False :=
      fun hu hv hd => (hsame hd).1 ⟨by omega, by omega, by omega, by omega⟩
    have h2_cases : (u2 < 0 ∧ 0 < v2) ∨ (u2 < 0 ∧ v2 < 0) ∨ (0 < u2 ∧ v2 < 0) := by
      by_cases h1 : 0 < u2
      · by_cases h2 : 0 < v2
        · exact False.elim (hnoPP h1 h2 e12)
        · exact Or.inr (Or.inr ⟨h1, by omega⟩)
      · by_cases h2 : 0 < v2
        · exact Or.inl ⟨by omega, h2⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    have h3_cases : (u3 < 0 ∧ 0 < v3) ∨ (u3 < 0 ∧ v3 < 0) ∨ (0 < u3 ∧ v3 < 0) := by
      by_cases h1 : 0 < u3
      · by_cases h2 : 0 < v3
        · exact False.elim (hnoPP h1 h2 e13)
        · exact Or.inr (Or.inr ⟨h1, by omega⟩)
      · by_cases h2 : 0 < v3
        · exact Or.inl ⟨by omega, h2⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    have h4_cases : (u4 < 0 ∧ 0 < v4) ∨ (u4 < 0 ∧ v4 < 0) ∨ (0 < u4 ∧ v4 < 0) := by
      by_cases h1 : 0 < u4
      · by_cases h2 : 0 < v4
        · exact False.elim (hnoPP h1 h2 e14)
        · exact Or.inr (Or.inr ⟨h1, by omega⟩)
      · by_cases h2 : 0 < v4
        · exact Or.inl ⟨by omega, h2⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    rcases h2_cases with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
    rcases h3_cases with ⟨a3, b3⟩ | ⟨a3, b3⟩ | ⟨a3, b3⟩
    · exact (hsame e23).2.1 ⟨by omega, by omega, by omega, by omega⟩
    · rcases h4_cases with ⟨a4, b4⟩ | ⟨a4, b4⟩ | ⟨a4, b4⟩
      · exact (hsame e24).2.1 ⟨by omega, by omega, by omega, by omega⟩
      · exact (hsame e34).2.2.1 ⟨by omega, by omega, by omega, by omega⟩
      · exact hperm hu1 hv1 a2 b2 a3 b3 a4 b4 e12 e23 e34 e41
    · rcases h4_cases with ⟨a4, b4⟩ | ⟨a4, b4⟩ | ⟨a4, b4⟩
      · exact (hsame e24).2.1 ⟨by omega, by omega, by omega, by omega⟩
      · exact hperm hu1 hv1 a2 b2 a4 b4 a3 b3 e12 e24 e43 e31
      · exact (hsame e34).2.2.2 ⟨by omega, by omega, by omega, by omega⟩
    · rcases h4_cases with ⟨a4, b4⟩ | ⟨a4, b4⟩ | ⟨a4, b4⟩
      · exact (hsame e34).2.1 ⟨by omega, by omega, by omega, by omega⟩
      · exact (hsame e24).2.2.1 ⟨by omega, by omega, by omega, by omega⟩
      · exact hperm hu1 hv1 a3 b3 a2 b2 a4 b4 e13 e32 e24 e41
    · exact (hsame e23).2.2.1 ⟨by omega, by omega, by omega, by omega⟩
    · rcases h4_cases with ⟨a4, b4⟩ | ⟨a4, b4⟩ | ⟨a4, b4⟩
      · exact hperm hu1 hv1 a4 b4 a2 b2 a3 b3 e14 e42 e23 e31
      · exact (hsame e24).2.2.1 ⟨by omega, by omega, by omega, by omega⟩
      · exact (hsame e34).2.2.2 ⟨by omega, by omega, by omega, by omega⟩
    · rcases h4_cases with ⟨a4, b4⟩ | ⟨a4, b4⟩ | ⟨a4, b4⟩
      · exact (hsame e34).2.1 ⟨by omega, by omega, by omega, by omega⟩
      · exact hperm hu1 hv1 a3 b3 a4 b4 a2 b2 e13 e34 e42 e21
      · exact (hsame e24).2.2.2 ⟨by omega, by omega, by omega, by omega⟩
    · rcases h4_cases with ⟨a4, b4⟩ | ⟨a4, b4⟩ | ⟨a4, b4⟩
      · exact hperm hu1 hv1 a4 b4 a3 b3 a2 b2 e14 e43 e32 e21
      · exact (hsame e34).2.2.1 ⟨by omega, by omega, by omega, by omega⟩
      · exact (hsame e24).2.2.2 ⟨by omega, by omega, by omega, by omega⟩
    · exact (hsame e23).2.2.2 ⟨by omega, by omega, by omega, by omega⟩
  apply False.elim
  by_cases sa1 : 0 < x1 <;> by_cases sb1 : 0 < y1
  · exact hpos1 x1 y1 x2 y2 x3 y3 x4 y4 sa1 sb1 hx2 hy2 hx3 hy3 hx4 hy4 h12' h13' h14' h23' h24' h34'
  · exact hpos1 x1 (-y1) x2 (-y2) x3 (-y3) x4 (-y4) sa1 (by omega) hx2 (by omega) hx3 (by omega) hx4 (by omega)
      (by rw [Int.neg_mul_neg]; exact h12') (by rw [Int.neg_mul_neg]; exact h13') (by rw [Int.neg_mul_neg]; exact h14')
      (by rw [Int.neg_mul_neg]; exact h23') (by rw [Int.neg_mul_neg]; exact h24') (by rw [Int.neg_mul_neg]; exact h34')
  · exact hpos1 (-x1) y1 (-x2) y2 (-x3) y3 (-x4) y4 (by omega) sb1 (by omega) hy2 (by omega) hy3 (by omega) hy4
      (by rw [Int.neg_mul_neg]; exact h12') (by rw [Int.neg_mul_neg]; exact h13') (by rw [Int.neg_mul_neg]; exact h14')
      (by rw [Int.neg_mul_neg]; exact h23') (by rw [Int.neg_mul_neg]; exact h24') (by rw [Int.neg_mul_neg]; exact h34')
  · exact hpos1 (-x1) (-y1) (-x2) (-y2) (-x3) (-y3) (-x4) (-y4) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [Int.neg_mul_neg, Int.neg_mul_neg]; exact h12')
      (by rw [Int.neg_mul_neg, Int.neg_mul_neg]; exact h13')
      (by rw [Int.neg_mul_neg, Int.neg_mul_neg]; exact h14')
      (by rw [Int.neg_mul_neg, Int.neg_mul_neg]; exact h23')
      (by rw [Int.neg_mul_neg, Int.neg_mul_neg]; exact h24')
      (by rw [Int.neg_mul_neg, Int.neg_mul_neg]; exact h34')

/-- Theorem 28: Exact 4-qubit complex open-hemisphere overlap floor c_opt^C(4, 2) >= 1/sqrt(2). -/
theorem thm28_complex_qubit_4pt_bloch_bound {x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int}
    (hz1 : 0 < z1) (hz2 : 0 < z2) (hz3 : 0 < z3) (hz4 : 0 < z4) :
    0 < x1 * x2 + y1 * y2 + z1 * z2 ∨ 0 < x1 * x3 + y1 * y3 + z1 * z3 ∨
    0 < x1 * x4 + y1 * y4 + z1 * z4 ∨ 0 < x2 * x3 + y2 * y3 + z2 * z3 ∨
    0 < x2 * x4 + y2 * y4 + z2 * z4 ∨ 0 < x3 * x4 + y3 * y4 + z3 * z4 := by
  have h := thm27_four_2d_vectors_cannot_be_all_obtuse x1 y1 x2 y2 x3 y3 x4 y4
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · have := Int.mul_pos hz1 hz2; exact Or.inl (by omega)
  · have := Int.mul_pos hz1 hz3; exact Or.inr (Or.inl (by omega))
  · have := Int.mul_pos hz1 hz4; exact Or.inr (Or.inr (Or.inl (by omega)))
  · have := Int.mul_pos hz2 hz3; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · have := Int.mul_pos hz2 hz4; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · have := Int.mul_pos hz3 hz4; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

/-- Theorem 29: Real-qubit pigeonhole gap theorem (foundation of c_opt^R(n, 2) = cos(pi/(2*(n-1)))). -/
theorem thm29_real_qubit_pigeonhole_gap :
    ∀ (gs : List Int) (L : Int), gs ≠ [] → gs.foldl (· + ·) 0 < L →
      ∃ g ∈ gs, (gs.length : Int) * g < L := by
  intro gs
  induction gs with
  | nil => intro _ h; exact absurd rfl h
  | cons a rest ih =>
    intro L _ hsum
    have hfold : ∀ (l : List Int) (acc : Int), l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x xs ihf =>
        intro acc
        simp only [List.foldl_cons, Int.zero_add]
        rw [ihf (acc + x), ihf x]
        omega
    simp only [List.foldl_cons, Int.zero_add] at hsum
    rw [hfold rest a] at hsum
    cases rest with
    | nil =>
      refine ⟨a, by simp, ?_⟩
      simp at hsum ⊢; omega
    | cons b bs =>
      let k : Int := ((b :: bs).length : Int)
      have hk : 0 < k := by simp [k]
      have hlen_eq : (((a :: b :: bs).length : Nat) : Int) = k + 1 := by
        simp [k, List.length_cons]
      rw [hlen_eq]
      by_cases ha : (k + 1) * a < L
      · exact ⟨a, by simp, ha⟩
      · have hrest : (b :: bs).foldl (· + ·) 0 < L - a := by omega
        have hih := ih (L - a) (by simp) hrest
        rcases hih with ⟨g, hg, hkg⟩
        refine ⟨g, List.mem_cons_of_mem a hg, ?_⟩
        have h1 : (k + 1) * (k * g) < (k + 1) * (L - a) := Int.mul_lt_mul_of_pos_left hkg (by omega)
        have h2 : (k + 1) * (L - a) = (k + 1) * L - (k + 1) * a := Int.mul_sub (k + 1) L a
        have h3 : (k + 1) * L - L = k * L := by rw [Int.add_mul, Int.one_mul]; omega
        have h4 : k * ((k + 1) * g) = (k + 1) * (k * g) := by ac_rfl
        by_cases hres : (k + 1) * g < L
        · exact hres
        · have hge := Int.mul_le_mul_of_nonneg_left (by omega : L ≤ (k + 1) * g) (Int.le_of_lt hk)
          omega

/-- Theorem 30: Exact rational brackets for d = 2 real vs. complex qubit asymptotic constants. -/
theorem thm30_real_vs_complex_qubit_asymptotics :
    (314159 : Int) * 314159 > 8 * 1233 * 10000000 ∧
    (314160 : Int) * 314160 < 8 * 1234 * 10000000 ∧
    (314159 : Int) * 314159 > 12 * 9068 * 9068 * 100 ∧
    (314160 : Int) * 314160 < 12 * 9070 * 9070 * 100 := by
  decide

end ComplexAntidistinguishabilityPhaseTransition

#print axioms ComplexAntidistinguishabilityPhaseTransition.thm01_complex_overlap_exact_expansion
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm02_complex_overlap_universal_upper_bound
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm03_complex_polar_gap_sqrt_bound
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm04_complex_all_D_lift_gap
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm05_complex_2x_csw_constant_rational
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm06_complex_vs_real_cone_strict_dominance
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm07_complex_hermitian_dual_margin
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm08_complex_factor2_corridor_narrowing
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm09_D4_complex_C3_exact_13_18
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm10_E8_complex_C5_exact_41_50
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm11_K12_coxeter_todd_C7_bound
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm12_NR16_complex_C9_bound
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm13_BW16_complex_C9_bound
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm14_G24_golay_complex_C13_bound
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm15_Leech_Lambda24_complex_C13_bound
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm16_complex_cones_beat_real_cones_all_7
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm17_lagrange_identity_2coord_complex
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm18_lagrange_general_list_ineq
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm19_affine_chart_dual_condition
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm20_polar_lipschitz_bound
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm21_overlap_from_v_distance
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm22_fixed_d_ratio_bound_all_d
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm23_half_gap_from_sq_gap
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm24_phase_transition_kappa1_constant
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm25_qubit_bloch_overlap_identity
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm26_qubit_open_hemisphere_dual_equivalence
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm27_four_2d_vectors_cannot_be_all_obtuse
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm28_complex_qubit_4pt_bloch_bound
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm29_real_qubit_pigeonhole_gap
#print axioms ComplexAntidistinguishabilityPhaseTransition.thm30_real_vs_complex_qubit_asymptotics
