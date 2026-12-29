module

public import Lemmas.FiniteOrder

@[expose] public section


open Set

private theorem ncard_le_two_of_no_ordered_triple (E : Set ℝ)
    (h : ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, x < y → y < z → False) :
    E.Finite ∧ E.ncard ≤ 2 := by
  classical
  by_cases hs : E.Subsingleton
  · exact ⟨hs.finite, ((Set.ncard_le_one hs.finite).2 hs).trans (by decide)⟩
  · unfold Set.Subsingleton at hs
    push Not at hs
    obtain ⟨x, hx, y, hy, hxy⟩ := hs
    wlog hxy' : x < y generalizing x y
    · exact this y hy x hx hxy.symm (lt_of_le_of_ne (le_of_not_gt hxy') hxy.symm)
    have hin : E ⊆ {x, y} := by
      intro z hz
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra! hh
      rcases lt_or_gt_of_ne hh.1 with hzx | hxz
      · exact h z hz x hx y hy hzx hxy'
      · rcases lt_or_gt_of_ne hh.2 with hzy | hyz
        · exact h x hx z hz y hy hxz hzy
        · exact h x hx y hy z hz hxy' hyz
    have hf : ({x,y} : Set ℝ).Finite := (Set.finite_singleton y).insert x
    exact ⟨hf.subset hin, (Set.ncard_le_ncard hin hf).trans (Set.ncard_pair hxy).le⟩

private theorem level_deriv (K μ t w : ℝ) (hw : 0 < w) (hwt : w ≠ t) :
    HasDerivAt (Sentinel.oneLevel K μ t)
      (((w-t)^2*(1/w+1/4)-μ^2)/(2*(w-t)^2)) w := by
  have hden : 2 * (w - t) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hwt)
  have hd := (((Real.hasDerivAt_log hw.ne').div_const 2).const_add K).add
    ((hasDerivAt_id w).div_const 8) |>.add
    ((hasDerivAt_const w (μ^2)).div (((hasDerivAt_id w).sub_const t).const_mul 2) hden)
  convert hd using 1
  · rfl
  · dsimp [id]
    field_simp [hw.ne', sub_ne_zero.mpr hwt]
    ring

private noncomputable def levelNumerator (μ t w : ℝ) : ℝ := (w-t)^2*(1/w+1/4)-μ^2

private theorem levelNumerator_deriv (μ t w : ℝ) (hw : 0 < w) :
    HasDerivAt (levelNumerator μ t) ((w-t)*((w+t)/w^2+1/2)) w := by
  have hi : HasDerivAt (fun x : ℝ => 1/x) ((0*w - 1*1)/w^2) w :=
    (hasDerivAt_const w (1 : ℝ)).div (hasDerivAt_id w) hw.ne'
  have hd := ((((hasDerivAt_id w).sub_const t).pow 2).mul (hi.add_const (1/4))).sub_const (μ^2)
  convert hd using 1
  · rfl
  · dsimp [id]
    field_simp [hw.ne']
    ring

private theorem level_branch_bound (K μ t : ℝ) (D E : Set ℝ)
    (hD : Convex ℝ D) (hpos : ∀ w ∈ D, 0 < w ∧ w ≠ t)
    (hnum : Set.Subsingleton {w ∈ D | levelNumerator μ t w = 0})
    (hE : E ⊆ D) (heq : ∀ w ∈ E, Sentinel.oneLevel K μ t w = 0) :
    E.Finite ∧ E.ncard ≤ 2 := by
  refine ncard_le_two_of_no_ordered_triple E ?_
  intro x hx y hy z hz hxy hyz
  have hroll : ∀ u ∈ E, ∀ v ∈ E, u < v →
      ∃ r ∈ Set.Ioo u v, r ∈ D ∧ levelNumerator μ t r = 0 := by
    intro u hu v hv huv
    have hsub : Set.Icc u v ⊆ D := hD.ordConnected.out (hE hu) (hE hv)
    have hc : ContinuousOn (Sentinel.oneLevel K μ t) (Set.Icc u v) := by
      intro r hr
      obtain ⟨hr₀, hrt⟩ := hpos r (hsub hr)
      exact (level_deriv K μ t r hr₀ hrt).continuousAt.continuousWithinAt
    obtain ⟨r, hr, hrd⟩ := exists_deriv_eq_zero huv hc ((heq u hu).trans (heq v hv).symm)
    have hrD := hsub (Ioo_subset_Icc_self hr)
    obtain ⟨hr₀, hrt⟩ := hpos r hrD
    rw [(level_deriv K μ t r hr₀ hrt).deriv] at hrd
    exact ⟨r, hr, hrD, (div_eq_zero_iff.mp hrd).resolve_right (by positivity)⟩
  obtain ⟨u, hu, huD, hu0⟩ := hroll x hx y hy hxy
  obtain ⟨v, hv, hvD, hv0⟩ := hroll y hy z hz hyz
  exact (ne_of_lt (hu.2.trans hv.1)) (hnum ⟨huD, hu0⟩ ⟨hvD, hv0⟩)

theorem Sentinel.onelevel_two (K μ t : ℝ) (ht : 0 < t) : (let E : Set ℝ := {w | 0 < w ∧ (μ = 0 ∨ w ≠ t) ∧ Sentinel.oneLevel K μ t w = 0}; E.Finite ∧ E.ncard ≤ 2) := by
  let E : Set ℝ := {w | 0 < w ∧ (μ = 0 ∨ w ≠ t) ∧ Sentinel.oneLevel K μ t w = 0}
  change E.Finite ∧ E.ncard ≤ 2
  let J : ℝ → ℝ := fun w => K + Real.log w / 2 + w/8
  have hj : StrictMonoOn J (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hl := Real.strictMonoOn_log hx hy hxy
    dsimp [J]
    linarith
  by_cases hμ : μ = 0
  · have hs : E.Subsingleton := by
      intro x hx y hy
      obtain ⟨hx, _, hfx⟩ := hx
      obtain ⟨hy, _, hfy⟩ := hy
      have h₁ : J x = 0 := by simpa [J, Sentinel.oneLevel, hμ] using hfx
      have h₂ : J y = 0 := by simpa [J, Sentinel.oneLevel, hμ] using hfy
      exact hj.injOn hx hy (h₁.trans h₂.symm)
    exact ⟨hs.finite, ((Set.ncard_le_one hs.finite).2 hs).trans (by decide)⟩
  have hmu2 : 0 < μ^2 := sq_pos_of_ne_zero hμ
  have hl : ∀ w ∈ E, w < t → 0 < J t := by
    intro w hw hwt
    obtain ⟨hw, _, hz⟩ := hw
    have hj' := hj hw ht hwt
    have hd : μ^2 / (2*(w-t)) < 0 := div_neg_of_pos_of_neg hmu2 (by linarith)
    change J w + μ^2 / (2*(w-t)) = 0 at hz
    linarith
  have hr : ∀ w ∈ E, t < w → J t < 0 := by
    intro w hw hwt
    obtain ⟨hw, _, hz⟩ := hw
    have hj' := hj ht hw hwt
    have hd : 0 < μ^2 / (2*(w-t)) := div_pos hmu2 (by linarith)
    change J w + μ^2 / (2*(w-t)) = 0 at hz
    linarith
  have hz : ∀ w ∈ E, Sentinel.oneLevel K μ t w = 0 := fun w hw => hw.2.2
  by_cases hleft : ∃ w ∈ E, w < t
  · obtain ⟨w, hw, hwt⟩ := hleft
    have hin : E ⊆ Set.Ioo 0 t := by
      intro v hv
      refine ⟨hv.1, ?_⟩
      exact (lt_or_gt_of_ne (hv.2.1.resolve_left hμ)).resolve_right
        (fun htv => (not_lt_of_gt (hl w hw hwt)) (hr v hv htv))
    have hm : StrictAntiOn (levelNumerator μ t) (Set.Ioo 0 t) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioo 0 t)
      · intro r h
        exact (levelNumerator_deriv μ t r h.1).continuousAt.continuousWithinAt
      · intro r h
        have hh : r ∈ Set.Ioo 0 t := interior_subset h
        have hr₀ : 0 < r := hh.1
        rw [(levelNumerator_deriv μ t r hr₀).deriv]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hh.2) (by positivity)
    exact level_branch_bound K μ t _ E (convex_Ioo 0 t)
      (fun r h => ⟨h.1, h.2.ne⟩)
      (fun _ hx _ hy => hm.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)) hin hz
  · have hin : E ⊆ Set.Ioi t := by
      intro w hw
      exact (lt_or_gt_of_ne (hw.2.1.resolve_left hμ)).resolve_left (fun h => hleft ⟨w, hw, h⟩)
    have hm : StrictMonoOn (levelNumerator μ t) (Set.Ioi t) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi t)
      · intro r h
        exact (levelNumerator_deriv μ t r (ht.trans h)).continuousAt.continuousWithinAt
      · intro r h
        have hh : r ∈ Set.Ioi t := interior_subset h
        have hr₀ : 0 < r := ht.trans hh
        rw [(levelNumerator_deriv μ t r hr₀).deriv]
        exact mul_pos (sub_pos.mpr hh) (by positivity)
    exact level_branch_bound K μ t _ E (convex_Ioi t)
      (fun r h => ⟨ht.trans h, (show t < r from h).ne'⟩)
      (fun _ hx _ hy => hm.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)) hin hz

#print axioms Sentinel.onelevel_two
