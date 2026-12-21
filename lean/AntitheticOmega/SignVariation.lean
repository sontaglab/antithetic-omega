import AntitheticOmega.Imports

/-!
# Sign variations on `ℝ⁴`

`sMinus x` = number of sign changes of `x` after deleting zero entries (`s⁻` in the papers),
`sPlus x`  = maximal number of sign changes over all ways of replacing zeros by `±1` (`s⁺`).

Everything is reduced to the finite combinatorics of sign vectors `Fin 4 → SignType`,
which is checked by exhaustive case analysis.
-/

namespace Antithetic

open Filter Topology

/-- The ambient space `ℝ⁴` (with the sup norm). -/
abbrev V4 := Fin 4 → ℝ

/-! ### Combinatorics on sign vectors -/

/-- number of adjacent unequal pairs in a list -/
def changes : List SignType → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + changes (b :: l)
  | _ => 0

/-- `s⁻` of a sign vector -/
def smS (σ : Fin 4 → SignType) : ℕ :=
  changes ([σ 0, σ 1, σ 2, σ 3].filter (fun s => s ≠ 0))

/-- replace the zero entries of `σ` according to `τ` -/
def fill (σ : Fin 4 → SignType) (τ : Fin 4 → Bool) : Fin 4 → SignType :=
  fun i => if σ i = 0 then (if τ i then 1 else -1) else σ i

/-- all `16` ways of filling zeros -/
def boolVecs : List (Fin 4 → Bool) :=
  [true, false].flatMap fun a => [true, false].flatMap fun b =>
    [true, false].flatMap fun c => [true, false].map fun d => ![a, b, c, d]

/-- `s⁺` of a sign vector -/
def spS (σ : Fin 4 → SignType) : ℕ :=
  (boolVecs.map fun τ => smS (fill σ τ)).foldr max 0

/-- the alternating sign twist `D = diag(1,-1,1,-1)` on sign vectors -/
def altS (σ : Fin 4 → SignType) : Fin 4 → SignType := ![σ 0, -σ 1, σ 2, -σ 3]

/-- `τ` refines `σ`: it agrees with `σ` wherever `σ` is nonzero -/
def Refines (τ σ : Fin 4 → SignType) : Prop := ∀ i, σ i ≠ 0 → τ i = σ i

lemma eta4 (σ : Fin 4 → SignType) : σ = ![σ 0, σ 1, σ 2, σ 3] := by
  ext i; fin_cases i <;> rfl

lemma vec_exists (σ : Fin 4 → SignType) : ∃ a b c d, σ = ![a, b, c, d] :=
  ⟨_, _, _, _, eta4 σ⟩

lemma smS_le_spS_all : ∀ a b c d : SignType, smS ![a, b, c, d] ≤ spS ![a, b, c, d] := by
  decide +kernel

lemma smS_le_spS (σ : Fin 4 → SignType) : smS σ ≤ spS σ := by
  obtain ⟨a, b, c, d, rfl⟩ := vec_exists σ
  exact smS_le_spS_all a b c d

lemma smS_alt_all : ∀ a b c d : SignType, smS (altS ![a, b, c, d]) + spS ![a, b, c, d] = 3 := by
  decide +kernel

lemma smS_alt (σ : Fin 4 → SignType) : smS (altS σ) + spS σ = 3 := by
  obtain ⟨a, b, c, d, rfl⟩ := vec_exists σ
  exact smS_alt_all a b c d

lemma smS_neg_all : ∀ a b c d : SignType,
    smS (fun i => -![a, b, c, d] i) = smS ![a, b, c, d] ∧
    spS (fun i => -![a, b, c, d] i) = spS ![a, b, c, d] := by
  decide +kernel

lemma smS_neg (σ : Fin 4 → SignType) :
    smS (fun i => -σ i) = smS σ ∧ spS (fun i => -σ i) = spS σ := by
  obtain ⟨a, b, c, d, rfl⟩ := vec_exists σ
  exact smS_neg_all a b c d

lemma smS_zero : smS (fun _ => 0) = 0 := by decide +kernel
lemma spS_zero : spS (fun _ => 0) = 3 := by decide +kernel

set_option maxHeartbeats 0 in
lemma refines_all : ∀ a b c d a' b' c' d' : SignType,
    (a ≠ 0 → a' = a) → (b ≠ 0 → b' = b) → (c ≠ 0 → c' = c) → (d ≠ 0 → d' = d) →
    smS ![a, b, c, d] ≤ smS ![a', b', c', d'] ∧ spS ![a', b', c', d'] ≤ spS ![a, b, c, d] := by
  decide +kernel

/-- Refinement (zeros turned into signs) can only increase `s⁻` and decrease `s⁺`. -/
lemma refines_mono (σ τ : Fin 4 → SignType) (h : Refines τ σ) :
    smS σ ≤ smS τ ∧ spS τ ≤ spS σ := by
  obtain ⟨a, b, c, d, rfl⟩ := vec_exists σ
  obtain ⟨a', b', c', d', rfl⟩ := vec_exists τ
  exact refines_all a b c d a' b' c' d' (h 0) (h 1) (h 2) (h 3)

/-- A sign vector with a strict `+ - +` or `- + -` subpattern has `s⁻ ≥ 2`. -/
lemma two_le_smS_of_pattern_vec : ∀ a b c d : SignType,
    ((a = 1 ∧ b = -1 ∧ c = 1) ∨ (a = -1 ∧ b = 1 ∧ c = -1) ∨
     (a = 1 ∧ b = -1 ∧ d = 1) ∨ (a = -1 ∧ b = 1 ∧ d = -1) ∨
     (a = 1 ∧ c = -1 ∧ d = 1) ∨ (a = -1 ∧ c = 1 ∧ d = -1) ∨
     (b = 1 ∧ c = -1 ∧ d = 1) ∨ (b = -1 ∧ c = 1 ∧ d = -1)) →
    2 ≤ smS ![a, b, c, d] := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ### Sign variations of real vectors -/

/-- the sign vector of `x` -/
noncomputable def sgnV (x : V4) : Fin 4 → SignType := fun i => SignType.sign (x i)

/-- `s⁻(x)` -/
noncomputable def sMinus (x : V4) : ℕ := smS (sgnV x)

/-- `s⁺(x)` -/
noncomputable def sPlus (x : V4) : ℕ := spS (sgnV x)

/-- `P²₋ = {x | s⁻(x) ≤ 1}` -/
def P2m : Set V4 := {x | sMinus x ≤ 1}

/-- `P²₊ = {x | s⁺(x) ≤ 1}` -/
def P2p : Set V4 := {x | sPlus x ≤ 1}

lemma sMinus_le_sPlus (x : V4) : sMinus x ≤ sPlus x := smS_le_spS _

lemma P2p_subset_P2m : P2p ⊆ P2m := fun x hx => le_trans (sMinus_le_sPlus x) hx

lemma sMinus_zero : sMinus 0 = 0 := by
  have : sgnV 0 = fun _ => 0 := by ext i; simp [sgnV]
  simp [sMinus, this, smS_zero]

lemma sPlus_zero : sPlus 0 = 3 := by
  have : sgnV 0 = fun _ => 0 := by ext i; simp [sgnV]
  simp [sPlus, this, spS_zero]

lemma sgnV_smul (c : ℝ) (x : V4) : sgnV (c • x) = fun i => SignType.sign c * sgnV x i := by
  ext i; simp [sgnV, sign_mul]

lemma sMinus_smul {c : ℝ} (hc : c ≠ 0) (x : V4) : sMinus (c • x) = sMinus x := by
  unfold sMinus; rw [sgnV_smul]
  rcases lt_or_gt_of_ne hc with h | h
  · simp only [sign_neg h, neg_one_mul]
    exact (smS_neg _).1
  · simp [sign_pos h]

lemma sPlus_smul {c : ℝ} (hc : c ≠ 0) (x : V4) : sPlus (c • x) = sPlus x := by
  unfold sPlus; rw [sgnV_smul]
  rcases lt_or_gt_of_ne hc with h | h
  · simp only [sign_neg h, neg_one_mul]
    exact (smS_neg _).2
  · simp [sign_pos h]

lemma P2m_smul (c : ℝ) {x : V4} (hx : x ∈ P2m) : c • x ∈ P2m := by
  by_cases hc : c = 0
  · subst hc; simp [P2m, sMinus_zero]
  · simpa [P2m, sMinus_smul hc] using hx

/-! ### The twist `D = diag(1,-1,1,-1)` -/

/-- `D x = (x₀, -x₁, x₂, -x₃)` as a linear equivalence (an involution). -/
def Dmap : V4 →ₗ[ℝ] V4 where
  toFun x := ![x 0, -x 1, x 2, -x 3]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp

lemma Dmap_invol (x : V4) : Dmap (Dmap x) = x := by
  ext i; fin_cases i <;> simp [Dmap]

def Dequiv : V4 ≃ₗ[ℝ] V4 := LinearEquiv.ofInvolutive Dmap Dmap_invol

lemma sgnV_D (x : V4) : sgnV (Dmap x) = altS (sgnV x) := by
  ext i; fin_cases i <;> simp [sgnV, Dmap, altS, Left.sign_neg]

/-- **Duality**: `s⁻(Dx) = 3 - s⁺(x)`. -/
lemma sMinus_D (x : V4) : sMinus (Dmap x) + sPlus x = 3 := by
  unfold sMinus sPlus; rw [sgnV_D]; exact smS_alt _

/-! ### Semicontinuity: `P²₋` is closed, `P²₊` is open -/

lemma eventually_refines (x : V4) : ∀ᶠ y in 𝓝 x, Refines (sgnV y) (sgnV x) := by
  have : ∀ i : Fin 4, ∀ᶠ y in 𝓝 x, (sgnV x i ≠ 0 → sgnV y i = sgnV x i) := by
    intro i
    rcases lt_trichotomy (x i) 0 with h | h | h
    · have hc : ContinuousAt (fun y : V4 => y i) x := (continuous_apply i).continuousAt
      filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
      intro _; simp [sgnV, sign_neg h, sign_neg hy]
    · exact Eventually.of_forall fun y hy => by simp [sgnV, h] at hy
    · have hc : ContinuousAt (fun y : V4 => y i) x := (continuous_apply i).continuousAt
      filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
      intro _; simp [sgnV, sign_pos h, sign_pos hy]
  filter_upwards [eventually_all.2 this] with y hy using hy

lemma isOpen_sMinus_ge (k : ℕ) : IsOpen {x : V4 | k ≤ sMinus x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [eventually_refines x] with y hy
  exact le_trans hx (refines_mono _ _ hy).1

lemma isOpen_P2p : IsOpen P2p := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [eventually_refines x] with y hy
  exact le_trans (refines_mono _ _ hy).2 hx

lemma isClosed_P2m : IsClosed P2m := by
  have : P2m = {x : V4 | 2 ≤ sMinus x}ᶜ := by
    ext x; simp only [P2m, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]; omega
  rw [this]; exact (isOpen_sMinus_ge 2).isClosed_compl

lemma P2p_subset_interior_P2m : P2p ⊆ interior P2m :=
  interior_maximal P2p_subset_P2m isOpen_P2p

/-! ### `P²₋` contains no 3-dimensional subspace -/

/-- Every nonzero vector of the plane `{(a+b, -a, a-b, b)}` has `s⁻ ≥ 2`. -/
lemma plane_two_le (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    2 ≤ sMinus ![a + b, -a, a - b, b] := by
  unfold sMinus
  rw [eta4 (sgnV _)]
  apply two_le_smS_of_pattern_vec
  simp only [sgnV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rcases lt_trichotomy a 0 with ha | ha | ha
  · -- a < 0, so x₁ = -a > 0
    rcases lt_or_ge a b with hb | hb
    · rcases lt_or_ge b (-a) with hb' | hb'
      · -- a < b < -a : (x₀,x₁,x₂) = (-,+,-)
        exact Or.inr (Or.inl ⟨sign_neg (by linarith), sign_pos (by linarith),
          sign_neg (by linarith)⟩)
      · -- b ≥ -a : (x₁,x₂,x₃) = (+,-,+)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨sign_pos (by linarith), sign_neg (by linarith), sign_pos (by linarith)⟩))))))
    · -- b ≤ a < 0 : (x₀,x₁,x₃) = (-,+,-)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sign_neg (by linarith), sign_pos (by linarith),
        sign_neg (by linarith)⟩)))
  · -- a = 0 : x = (b, 0, -b, b)
    subst ha
    have hb : b ≠ 0 := by simpa using h
    rcases lt_or_gt_of_ne hb with hb | hb
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨sign_neg (by linarith), sign_pos (by linarith), sign_neg (by linarith)⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨sign_pos (by linarith), sign_neg (by linarith), sign_pos (by linarith)⟩))))
  · -- a > 0, so x₁ = -a < 0
    rcases lt_or_ge b a with hb | hb
    · rcases lt_or_ge (-a) b with hb' | hb'
      · -- -a < b < a : (x₀,x₁,x₂) = (+,-,+)
        exact Or.inl ⟨sign_pos (by linarith), sign_neg (by linarith), sign_pos (by linarith)⟩
      · -- b ≤ -a : (x₁,x₂,x₃) = (-,+,-)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨sign_neg (by linarith), sign_pos (by linarith), sign_neg (by linarith)⟩))))))
    · -- b ≥ a > 0 : (x₀,x₁,x₃) = (+,-,+)
      exact Or.inr (Or.inr (Or.inl ⟨sign_pos (by linarith), sign_neg (by linarith),
        sign_pos (by linarith)⟩))

/-- Two linear functionals whose common kernel is the plane above. -/
def ellMap : V4 →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 0 + x 1 - x 3, x 2 + x 1 + x 3]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

lemma eq_plane_of_ellMap {x : V4} (h : ellMap x = 0) :
    x = ![(-x 1) + x 3, -(-x 1), (-x 1) - x 3, x 3] := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [ellMap] at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

/-- `ellMap` restricted to a subspace -/
def ellOn (S : Submodule ℝ V4) : S →ₗ[ℝ] (Fin 2 → ℝ) := ellMap.comp S.subtype

lemma finrank_range_ellOn (S : Submodule ℝ V4) :
    Module.finrank ℝ (LinearMap.range (ellOn S)) ≤ 2 := by
  have := Submodule.finrank_le (LinearMap.range (ellOn S))
  rwa [Module.finrank_fin_fun] at this

lemma exists_ker_ellOn (S : Submodule ℝ V4) (hS : 3 ≤ Module.finrank ℝ S) :
    ∃ y : S, y ≠ 0 ∧ ellMap (y : V4) = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (ellOn S)
  have h2 := finrank_range_ellOn S
  have h3 : 0 < Module.finrank ℝ (LinearMap.ker (ellOn S)) := by omega
  have hne : LinearMap.ker (ellOn S) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h3; exact lt_irrefl _ h3
  obtain ⟨y, hyk, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨y, hy, LinearMap.mem_ker.1 hyk⟩

/-- **`P²₋` is a cone of rank 2**: every subspace of `ℝ⁴` of dimension `≥ 3` contains a
nonzero vector with `s⁻ ≥ 2`. -/
theorem no_three_dim (S : Submodule ℝ V4) (hS : 3 ≤ Module.finrank ℝ S) :
    ∃ x ∈ S, x ≠ 0 ∧ 2 ≤ sMinus x := by
  obtain ⟨y, hy, hyL⟩ := exists_ker_ellOn S hS
  have hy0 : (y : V4) ≠ 0 := fun h0 => hy (Subtype.ext h0)
  refine ⟨(y : V4), y.2, hy0, ?_⟩
  rw [eq_plane_of_ellMap hyL]
  apply plane_two_le
  by_contra hc
  push_neg at hc
  apply hy0
  rw [eq_plane_of_ellMap hyL]
  ext i; fin_cases i <;> simp <;> linarith [hc.1, hc.2]

end Antithetic
