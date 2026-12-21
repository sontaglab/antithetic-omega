import AntitheticOmega.SignVariation

/-!
# The antithetic system: algebraic facts

```
ẋ₁ = α₁ - α₂ x₁ x₄,  ẋ₂ = α₃ x₁ - α₄ x₂,  ẋ₃ = α₅ x₂ - α₆ x₃,  ẋ₄ = α₇ x₃ - α₈ x₁ x₄
```
(indices shifted to `0,1,2,3` in Lean).
-/

namespace Antithetic

/-- Positive parameters `α₁,…,α₈`. -/
structure Params where
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  a4 : ℝ
  a5 : ℝ
  a6 : ℝ
  a7 : ℝ
  a8 : ℝ
  h1 : 0 < a1
  h2 : 0 < a2
  h3 : 0 < a3
  h4 : 0 < a4
  h5 : 0 < a5
  h6 : 0 < a6
  h7 : 0 < a7
  h8 : 0 < a8

variable (P : Params)

/-- The vector field. -/
def F (x : V4) : V4 :=
  ![P.a1 - P.a2 * x 0 * x 3, P.a3 * x 0 - P.a4 * x 1, P.a5 * x 1 - P.a6 * x 2,
    P.a7 * x 2 - P.a8 * x 0 * x 3]

/-- The equilibrium `e`. -/
noncomputable def eqm : V4 :=
  ![P.a1 * P.a4 * P.a6 * P.a8 / (P.a2 * P.a3 * P.a5 * P.a7), P.a1 * P.a6 * P.a8 / (P.a2 * P.a5 * P.a7),
    P.a1 * P.a8 / (P.a2 * P.a7), P.a3 * P.a5 * P.a7 / (P.a4 * P.a6 * P.a8)]

lemma eqm_pos (i : Fin 4) : 0 < eqm P i := by
  have := P.h1; have := P.h2; have := P.h3; have := P.h4
  have := P.h5; have := P.h6; have := P.h7; have := P.h8
  fin_cases i <;> simp [eqm] <;> positivity

lemma F_eqm : F P (eqm P) = 0 := by
  have := P.h1; have := P.h2; have := P.h3; have := P.h4
  have := P.h5; have := P.h6; have := P.h7; have := P.h8
  ext i; fin_cases i <;> simp [F, eqm] <;> field_simp <;> ring

/-- `e` is the **unique** equilibrium in all of `ℝ⁴`. -/
lemma eq_eqm_of_F_eq_zero {x : V4} (h : F P x = 0) : x = eqm P := by
  have := P.h1; have := P.h2; have := P.h3; have := P.h4
  have := P.h5; have := P.h6; have := P.h7; have := P.h8
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp [F] at e0 e1 e2 e3
  -- `x₃ = α₁α₈/(α₂α₇)`, then back-substitute
  have hx2 : x 2 = P.a1 * P.a8 / (P.a2 * P.a7) := by
    have : P.a2 * x 0 * x 3 = P.a1 := by linarith
    field_simp
    nlinarith [this]
  have hx1 : x 1 = P.a6 * x 2 / P.a5 := by field_simp; linarith
  have hx0 : x 0 = P.a4 * x 1 / P.a3 := by field_simp; linarith
  have hx0pos : x 0 ≠ 0 := by
    intro h0; rw [h0] at e0; simp at e0; linarith
  have hx3 : x 3 = P.a1 / (P.a2 * x 0) := by field_simp; linarith
  ext i; fin_cases i
  · simp [eqm]; rw [hx0, hx1, hx2]; field_simp
  · simp [eqm]; rw [hx1, hx2]; field_simp
  · simp [eqm]; rw [hx2]
  · simp [eqm]; rw [hx3, hx0, hx1, hx2]; field_simp

/-- The Jacobian `J(y)`. -/
def Jm (y : V4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-P.a2 * y 3, 0, 0, -P.a2 * y 0;
     P.a3, -P.a4, 0, 0;
     0, P.a5, -P.a6, 0;
     -P.a8 * y 3, 0, P.a7, -P.a8 * y 0]

/-- **Exact secant identity** (the field is quadratic):
`f(x) - f(e) = J((x+e)/2) (x - e)`.  So `z = x - e` solves the linear time-varying system
`ż = J((x(t)+e)/2) z`. -/
lemma secant (x : V4) :
    F P x - F P (eqm P) = (Jm P ((1 / 2 : ℝ) • (x + eqm P))).mulVec (x - eqm P) := by
  ext i; fin_cases i <;>
    simp [F, Jm, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- The sign pattern required by the Weiss–Margaliot criterion for strong 2-cooperativity
(pattern (6) of the CDC paper for `n = 4`) together with the irreducibility of the cycle
`1 → 2 → 3 → 4 → 1`. -/
structure TwoCoopPattern (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  zeros : M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 1 3 = 0 ∧ M 2 0 = 0 ∧ M 2 3 = 0 ∧ M 3 1 = 0
  sub : 0 < M 1 0 ∧ 0 < M 2 1 ∧ 0 < M 3 2
  corner : M 0 3 < 0 ∧ M 3 0 ≤ 0

/-- For every `x` in the closed orthant the secant matrix has the strongly-2-cooperative pattern;
irreducibility holds **without** assuming `x₁ > 0`, because `e₁ > 0`. -/
lemma secant_pattern (x : V4) (hx : ∀ i, 0 ≤ x i) :
    TwoCoopPattern (Jm P ((1 / 2 : ℝ) • (x + eqm P))) := by
  have := P.h2; have := P.h3; have := P.h5; have := P.h7; have := P.h8
  have he0 := eqm_pos P 0
  have he3 := eqm_pos P 3
  have hx0 := hx 0
  have hx3 := hx 3
  refine ⟨?_, ?_, ?_⟩
  · simp [Jm]
  · simp [Jm, P.h3, P.h5, P.h7]
  · simp [Jm]; constructor <;> nlinarith

/-- The quadratic remainder. -/
def gq (z : V4) : V4 := ![-P.a2 * z 0 * z 3, 0, 0, -P.a8 * z 0 * z 3]

/-- Exact Taylor expansion of the quadratic field. -/
lemma taylor (y z : V4) : F P (y + z) = F P y + (Jm P y).mulVec z + gq P z := by
  ext i; fin_cases i <;>
    simp [F, Jm, gq, dotProduct, Fin.sum_univ_four] <;> ring

/-- `f(e + z) = J(e) z + g(z)`. -/
lemma linearization (z : V4) :
    F P (eqm P + z) = (Jm P (eqm P)).mulVec z + gq P z := by
  rw [taylor, F_eqm, zero_add]

lemma gq_bound (z : V4) : ‖gq P z‖ ≤ (P.a2 + P.a8) * ‖z‖ ^ 2 := by
  have h2 := P.h2
  have h8 := P.h8
  have hz0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
  have hz3 : ‖z 3‖ ≤ ‖z‖ := norm_le_pi_norm z 3
  have hprod : ‖z 0‖ * ‖z 3‖ ≤ ‖z‖ ^ 2 := by
    rw [sq]; exact mul_le_mul hz0 hz3 (norm_nonneg _) (norm_nonneg _)
  have hnn : 0 ≤ (P.a2 + P.a8) * ‖z‖ ^ 2 := by positivity
  have hbd : ∀ a : ℝ, 0 < a → a ≤ P.a2 + P.a8 → ‖-a * z 0 * z 3‖ ≤ (P.a2 + P.a8) * ‖z‖ ^ 2 := by
    intro a ha hale
    rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg ha.le, mul_assoc]
    calc a * (‖z 0‖ * ‖z 3‖) ≤ a * ‖z‖ ^ 2 := by gcongr
      _ ≤ (P.a2 + P.a8) * ‖z‖ ^ 2 := by gcongr
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i; fin_cases i
  · exact hbd P.a2 h2 (by linarith)
  · simpa [gq] using hnn
  · simpa [gq] using hnn
  · exact hbd P.a8 h8 (by linarith)

/-- **Cyclic form.** With `y = α₈ x₁ - α₂ x₄`:
`ẏ = α₁α₈ - α₂α₇ x₃` and `ẋ₁ = α₁ - α₈ x₁² + x₁ y`, so the system is a monotone cyclic
negative-feedback system `y → x₁ → x₂ → x₃ → y` in the sense of Mallet-Paret–Smith. -/
lemma cyclic_form (x : V4) :
    P.a8 * F P x 0 - P.a2 * F P x 3 = P.a1 * P.a8 - P.a2 * P.a7 * x 2 ∧
    F P x 0 = P.a1 - P.a8 * x 0 ^ 2 + x 0 * (P.a8 * x 0 - P.a2 * x 3) := by
  constructor <;> simp [F] <;> ring

end Antithetic
