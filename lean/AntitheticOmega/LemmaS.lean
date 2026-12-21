import AntitheticOmega.SignVariation

/-!
# Two cone lemmas

* `cone_estimate` : Lemma 2 of Margaliot–Wu–Sontag (CDC 2025), in a general finite-dimensional
  normed space.
* `lemmaS` : if a linear flow maps a closed "rank-`k`" cone `K` strictly into its interior and the
  "top" spectral subspace dominates the "bottom" one in backward time, then the bottom subspace meets
  `K` only at `0`.  (Abstract form of Lemma S in the write-up; the 2-dimensional case analysis of the
  paper proof is replaced by a Cantor-intersection argument, so no spectral classification is needed.)
* `corollaryS` : the specialization to `ℝ⁴`, `K = P²₋`, giving
  `E₃ \ {0} ⊆ {s⁻ ≥ 2}` and `E₁ \ {0} ⊆ P²₊`.
-/

namespace Antithetic

open Filter Topology Metric Set

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
lemma smul_normalize_mem {Q : Set E} (hcone : ∀ x ∈ Q, ∀ r : ℝ, 0 < r → r • x ∈ Q)
    {x : E} (hx : x ∉ Q) (hx0 : x ≠ 0) : ‖x‖⁻¹ • x ∉ Q := by
  intro hq
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have := hcone _ hq ‖x‖ hnx
  rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul] at this
  exact hx this

/-- **CDC Lemma 2.** If `Q` is an open cone and `ker T \ {0} ⊆ Q`, then `‖T x‖ ≥ c ‖x‖` off `Q`. -/
theorem cone_estimate (Q : Set E) (hQ : IsOpen Q) (hcone : ∀ x ∈ Q, ∀ r : ℝ, 0 < r → r • x ∈ Q)
    (T : E →L[ℝ] F) (hker : ∀ x, T x = 0 → x ≠ 0 → x ∈ Q) :
    ∃ c > 0, ∀ x, x ∉ Q → c * ‖x‖ ≤ ‖T x‖ := by
  set K := sphere (0 : E) 1 ∩ Qᶜ with hKdef
  have hKc : IsCompact K := (isCompact_sphere 0 1).inter_right hQ.isClosed_compl
  have hmemK : ∀ x, x ∉ Q → x ≠ 0 → ‖x‖⁻¹ • x ∈ K := by
    intro x hx hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
    exact ⟨by simp [norm_smul, hnx.ne'], smul_normalize_mem hcone hx hx0⟩
  by_cases hK : K.Nonempty
  · obtain ⟨m, hmK, hmin⟩ :=
      hKc.exists_isMinOn hK (continuous_norm.comp T.continuous).continuousOn
    have hm0 : m ≠ 0 := by
      intro h; have := hmK.1; simp [h] at this
    have hTm : T m ≠ 0 := fun h => hmK.2 (hker m h hm0)
    refine ⟨‖T m‖, norm_pos_iff.2 hTm, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have h1 : ‖T m‖ ≤ ‖T (‖x‖⁻¹ • x)‖ := hmin (hmemK x hx hx0)
      rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
      calc ‖T m‖ * ‖x‖ ≤ ‖x‖⁻¹ * ‖T x‖ * ‖x‖ := by gcongr
        _ = ‖T x‖ := by field_simp
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact absurd ⟨_, hmemK x hx hx0⟩ hK

/-- **Lemma S (abstract).** -/
theorem lemmaS (Φ : ℝ → E →L[ℝ] E) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hzero : ∀ x, Φ 0 x = x)
    (K : Set E) (hKc : IsClosed K) (hKsm : ∀ x ∈ K, ∀ c : ℝ, c • x ∈ K)
    (hpos : ∀ t > 0, ∀ x ∈ K, x ≠ 0 → Φ t x ∈ interior K)
    (Etop Ebot : Submodule ℝ E) (hdisj : Disjoint Etop Ebot)
    (hinv : ∀ t, ∀ x ∈ Ebot, Φ t x ∈ Ebot)
    (hdom : ∀ p ∈ Etop, ∀ w ∈ Ebot, w ≠ 0 →
      Tendsto (fun T => ‖Φ (-T) p‖ / ‖Φ (-T) w‖) atTop (𝓝 0))
    (hrank : ∀ S : Submodule ℝ E, Module.finrank ℝ Etop < Module.finrank ℝ S →
      ¬ (S : Set E) ⊆ K) :
    ∀ w ∈ Ebot, w ∈ K → w = 0 := by
  intro w hwB hwK
  by_contra hw0
  have hΦinv : ∀ t x, Φ (-t) (Φ t x) = x := by
    intro t x; rw [← hadd, neg_add_cancel, hzero]
  have hΦinv' : ∀ t x, Φ t (Φ (-t) x) = x := by
    intro t x; rw [← hadd, add_neg_cancel, hzero]
  have hΦne : ∀ t x, x ≠ 0 → Φ t x ≠ 0 := by
    intro t x hx h; apply hx; rw [← hΦinv t x, h, map_zero]
  have h0K : (0 : E) ∈ K := by simpa using hKsm w hwK 0
  have hfwd : ∀ t ≥ (0:ℝ), ∀ x ∈ K, Φ t x ∈ K := by
    intro t ht x hx
    rcases ht.lt_or_eq with ht | ht
    · by_cases hx0 : x = 0
      · simp [hx0, h0K]
      · exact interior_subset (hpos t ht x hx hx0)
    · rw [← ht, hzero]; exact hx
  -- the closed, forward-invariant cone `C = Ebot ∩ K`
  set C : Set E := {u | u ∈ Ebot ∧ u ∈ K} with hCdef
  have hCc : IsClosed C := (Submodule.isClosed_of_finiteDimensional Ebot).inter hKc
  have hCfwd : ∀ t ≥ (0:ℝ), ∀ u ∈ C, Φ t u ∈ C :=
    fun t ht u hu => ⟨hinv t u hu.1, hfwd t ht u hu.2⟩
  have hCsm : ∀ u ∈ C, ∀ c : ℝ, c • u ∈ C :=
    fun u hu c => ⟨Ebot.smul_mem c hu.1, hKsm u hu.2 c⟩
  -- nested compact sets of directions whose backward orbit stays in `C` up to time `n`
  let D : ℕ → Set E := fun n => sphere (0 : E) 1 ∩ (Φ (-(n : ℝ))) ⁻¹' C
  have hDcl : ∀ n, IsClosed (D n) :=
    fun n => isClosed_sphere.inter (IsClosed.preimage (Φ _).continuous hCc)
  have hD0 : IsCompact (D 0) :=
    (isCompact_sphere 0 1).inter_right (IsClosed.preimage (Φ _).continuous hCc)
  have hDmono : ∀ n, D (n + 1) ⊆ D n := by
    intro n u hu
    refine ⟨hu.1, ?_⟩
    have h1 := hCfwd 1 zero_le_one _ hu.2
    show Φ (-(n : ℝ)) u ∈ C
    rw [← hadd, show (1 : ℝ) + -((n + 1 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring] at h1
    exact h1
  have hDne : ∀ n, (D n).Nonempty := by
    intro n
    have hne := hΦne (n : ℝ) w hw0
    have hpos' : 0 < ‖Φ n w‖ := norm_pos_iff.2 hne
    refine ⟨‖Φ n w‖⁻¹ • Φ n w, by simp [norm_smul, hpos'.ne'], ?_⟩
    show Φ (-(n : ℝ)) (‖Φ n w‖⁻¹ • Φ n w) ∈ C
    rw [map_smul, hΦinv]
    exact hCsm w ⟨hwB, hwK⟩ _
  obtain ⟨v, hv⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hDmono hDne hD0 hDcl
  simp only [Set.mem_iInter] at hv
  have hv1 : ‖v‖ = 1 := by simpa using (hv 0).1
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv1
  have hvC : ∀ T ≥ (0 : ℝ), Φ (-T) v ∈ C := by
    intro T hT
    obtain ⟨n, hn⟩ := exists_nat_ge T
    have h1 := hCfwd ((n : ℝ) - T) (by linarith) _ (hv n).2
    rwa [← hadd, show (n : ℝ) - T + -(n : ℝ) = -T by ring] at h1
  have hvB : v ∈ Ebot := by
    have := (hvC 0 le_rfl).1
    rwa [neg_zero, hzero] at this
  -- a compact set of directions inside `interior K`
  set S : Set E := Φ 1 '' (C ∩ sphere 0 1) with hSdef
  have hScpt : IsCompact S :=
    ((isCompact_sphere 0 1).inter_left hCc).image (Φ 1).continuous
  have hSint : S ⊆ interior K := by
    rintro _ ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := by intro h; have := hu.2; simp [h] at this
    exact hpos 1 one_pos u hu.1.2 hu0
  obtain ⟨δ, hδ, hthick⟩ := hScpt.exists_thickening_subset_open isOpen_interior hSint
  -- key claim: `p + c v ∈ K` for `p ∈ Etop`, `c ≠ 0`
  have key : ∀ p ∈ Etop, ∀ c : ℝ, c ≠ 0 → p + c • v ∈ K := by
    intro p hp c hc
    have hlim := hdom p hp v hvB hv0
    set N := ‖Φ 1‖ with hN
    have hNnn : 0 ≤ N := norm_nonneg _
    have hcpos : 0 < |c| := abs_pos.2 hc
    have hε : 0 < δ * |c| / (N + 1) := by positivity
    obtain ⟨T, hTsmall, hT0⟩ :=
      ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (0 : ℝ))).exists
    set u := Φ (-(T + 1)) v with hu
    have huC : u ∈ C := hvC (T + 1) (by linarith)
    have hu0 : u ≠ 0 := hΦne _ v hv0
    set a := ‖u‖ with ha_def
    have ha : 0 < a := norm_pos_iff.2 hu0
    set sT := Φ 1 (a⁻¹ • u) with hsT_def
    have hsT : sT ∈ S := ⟨a⁻¹ • u, ⟨hCsm u huC _, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg ha.le,
        inv_mul_cancel₀ ha.ne']⟩, rfl⟩
    have hΦv : Φ (-T) v = a • sT := by
      rw [hsT_def, map_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, hu, ← hadd,
        show (1 : ℝ) + -(T + 1) = -T by ring]
    have hsT_le : ‖sT‖ ≤ N := by
      calc ‖sT‖ ≤ N * ‖a⁻¹ • u‖ := (Φ 1).le_opNorm _
        _ = N := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_cancel₀ ha.ne', mul_one]
    have hnorm_v : ‖Φ (-T) v‖ ≤ a * N := by
      rw [hΦv, norm_smul, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left hsT_le ha.le
    have hvpos : 0 < ‖Φ (-T) v‖ := norm_pos_iff.2 (hΦne _ v hv0)
    have h1 : ‖Φ (-T) p‖ < δ * |c| / (N + 1) * ‖Φ (-T) v‖ := by
      rwa [div_lt_iff₀ hvpos] at hTsmall
    have h2 : ‖Φ (-T) p‖ < δ * |c| * a := by
      have h3 : δ * |c| / (N + 1) * ‖Φ (-T) v‖ ≤ δ * |c| / (N + 1) * (a * N) := by gcongr
      have h4 : δ * |c| / (N + 1) * (a * N) ≤ δ * |c| * a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : 0 ≤ δ * |c| * a := by positivity
        nlinarith
      linarith
    have hca : 0 < |c| * a := by positivity
    have hsmall : ‖(c * a)⁻¹ • Φ (-T) p‖ < δ := by
      rw [norm_smul, norm_inv, norm_mul, Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
      calc (|c| * a)⁻¹ * ‖Φ (-T) p‖ < (|c| * a)⁻¹ * (δ * |c| * a) := by gcongr
        _ = δ := by
          have h1 : |c| ≠ 0 := hcpos.ne'
          have h2 : a ≠ 0 := ha.ne'
          field_simp
    have hy : sT + (c * a)⁻¹ • Φ (-T) p ∈ interior K := by
      apply hthick
      rw [Metric.mem_thickening_iff]
      exact ⟨sT, hsT, by rw [dist_eq_norm, add_sub_cancel_left]; exact hsmall⟩
    have hca0 : c * a ≠ 0 := mul_ne_zero hc ha.ne'
    have hR : (c * a) • (sT + (c * a)⁻¹ • Φ (-T) p) = (c * a) • sT + Φ (-T) p := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hca0, one_smul]
    have hΦy : Φ (-T) (p + c • v) = (c * a) • (sT + (c * a)⁻¹ • Φ (-T) p) := by
      rw [hR, map_add, map_smul, hΦv, smul_smul, add_comm]
    have hmem : Φ (-T) (p + c • v) ∈ K := by
      rw [hΦy]; exact hKsm _ (interior_subset hy) _
    have := hfwd T hT0 _ hmem
    rwa [hΦinv'] at this
  -- hence the `(dim Etop + 1)`-dimensional subspace `Etop ⊔ ℝ v` lies in `K`
  have hF : ((Etop ⊔ Submodule.span ℝ {v} : Submodule ℝ E) : Set E) ⊆ K := by
    intro y hy
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hq
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, add_zero]
      have hlim : Tendsto (fun n : ℕ => p + (1 / ((n : ℝ) + 1)) • v) atTop (𝓝 p) := by
        have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add (h0.smul_const v)
      exact hKc.mem_of_tendsto hlim (Eventually.of_forall fun n => key p hp _ (by positivity))
    · exact key p hp c hc
  apply hrank _ ?_ hF
  have hinf : Etop ⊓ Submodule.span ℝ {v} = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy2
    have h0 : c • v ∈ Etop ⊓ Ebot := Submodule.mem_inf.2 ⟨hy1, Ebot.smul_mem c hvB⟩
    rwa [hdisj.eq_bot] at h0
  have := Submodule.finrank_sup_add_finrank_inf_eq Etop (Submodule.span ℝ {v})
  rw [hinf, finrank_bot, finrank_span_singleton hv0] at this
  omega

end General

/-! ### Corollary S on `ℝ⁴` -/

/-- **Corollary S.**  For a linear flow on `ℝ⁴` that is strongly 2-positive (maps `P²₋ \ {0}` into
`P²₊`) and has a dominated splitting `E₁ ⊕ E₃` (top pair / bottom pair of eigenvalues):
`E₃ \ {0} ⊆ {s⁻ ≥ 2}` and `E₁ \ {0} ⊆ P²₊`. -/
theorem corollaryS (Φ : ℝ → V4 →L[ℝ] V4) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hzero : ∀ x, Φ 0 x = x)
    (hwm : ∀ t > 0, ∀ x : V4, x ≠ 0 → sMinus x ≤ 1 → sPlus (Φ t x) ≤ 1)
    (E1 E3 : Submodule ℝ V4) (hdisj : Disjoint E1 E3)
    (h1 : Module.finrank ℝ E1 = 2) (h3 : Module.finrank ℝ E3 = 2)
    (hinv1 : ∀ t, ∀ x ∈ E1, Φ t x ∈ E1) (hinv3 : ∀ t, ∀ x ∈ E3, Φ t x ∈ E3)
    (hdomB : ∀ p ∈ E1, ∀ w ∈ E3, w ≠ 0 →
      Tendsto (fun T => ‖Φ (-T) p‖ / ‖Φ (-T) w‖) atTop (𝓝 0))
    (hdomF : ∀ p ∈ E3, ∀ w ∈ E1, w ≠ 0 →
      Tendsto (fun T => ‖Φ T p‖ / ‖Φ T w‖) atTop (𝓝 0)) :
    (∀ x ∈ E3, x ≠ 0 → 2 ≤ sMinus x) ∧ (∀ x ∈ E1, x ≠ 0 → sPlus x ≤ 1) := by
  have hΦinv' : ∀ t x, Φ t (Φ (-t) x) = x := by
    intro t x; rw [← hadd, add_neg_cancel, hzero]
  constructor
  · -- bottom space `E₃` versus the cone `P²₋`
    intro x hx hx0
    by_contra hlt
    have hxK : x ∈ P2m := by show sMinus x ≤ 1; omega
    refine hx0 (lemmaS Φ hadd hzero P2m isClosed_P2m (fun y hy c => P2m_smul c hy)
      (fun t ht y hy hy0 => P2p_subset_interior_P2m (hwm t ht y hy0 hy))
      E1 E3 hdisj hinv3 hdomB ?_ x hx hxK)
    intro S hS hSK
    obtain ⟨y, hyS, -, hy2⟩ := no_three_dim S (by omega)
    have := hSK hyS
    simp only [P2m, Set.mem_ofPred_eq] at this
    omega
  · -- top space `E₁` versus the complementary cone `{s⁺ ≥ 2}`, in backward time
    intro x hx hx0
    by_contra hlt
    set K' : Set V4 := {y | 2 ≤ sPlus y} with hK'def
    have hK'c : IsClosed K' := by
      have : K' = P2pᶜ := by
        ext y; simp only [K', P2p, Set.mem_ofPred_eq, Set.mem_compl_iff]; omega
      rw [this]; exact isOpen_P2p.isClosed_compl
    have hint : {y : V4 | 2 ≤ sMinus y} ⊆ interior K' :=
      interior_maximal (fun y hy => le_trans hy (sMinus_le_sPlus y)) (isOpen_sMinus_ge 2)
    have hxK : x ∈ K' := by show 2 ≤ sPlus x; omega
    refine hx0 (lemmaS (fun t => Φ (-t)) ?_ ?_ K' hK'c ?_ ?_ E3 E1 hdisj.symm
      (fun t y hy => hinv1 (-t) y hy) ?_ ?_ x hx hxK)
    · intro s t y; show Φ (-(s + t)) y = Φ (-s) (Φ (-t) y); rw [← hadd, neg_add]
    · intro y; simp only [neg_zero]; exact hzero y
    · intro y hy c
      by_cases hc : c = 0
      · subst hc; show 2 ≤ sPlus _; rw [zero_smul, sPlus_zero]; omega
      · show 2 ≤ sPlus _; rw [sPlus_smul hc]; exact hy
    · intro t ht y hy hy0
      apply hint
      show 2 ≤ sMinus (Φ (-t) y)
      by_contra hlt'
      have hne : Φ (-t) y ≠ 0 := by
        intro h; apply hy0; rw [← hΦinv' t y, h, map_zero]
      have := hwm t ht _ hne (by omega)
      rw [hΦinv'] at this
      have hy' : 2 ≤ sPlus y := hy
      omega
    · intro p hp w hw hw0
      simpa only [neg_neg] using hdomF p hp w hw hw0
    · intro S hS hSK
      have hdim : 3 ≤ Module.finrank ℝ (S.map (Dequiv : V4 →ₗ[ℝ] V4)) := by
        rw [LinearEquiv.finrank_map_eq]; omega
      obtain ⟨z, hzS, -, hz2⟩ := no_three_dim _ hdim
      obtain ⟨y, hyS, rfl⟩ := Submodule.mem_map.1 hzS
      have hyK : 2 ≤ sPlus y := hSK hyS
      have := sMinus_D y
      have hD : (Dequiv : V4 →ₗ[ℝ] V4) y = Dmap y := rfl
      rw [hD] at hz2
      omega

end Antithetic
