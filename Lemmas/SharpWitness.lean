module

public import Lemmas.SentinelDefs

@[expose] public section


private theorem witness_ivt {f : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (hf : ContinuousOn f (Set.Icc l r))
    (hs : (f l < 0 ∧ 0 < f r) ∨ (0 < f l ∧ f r < 0)) :
    ∃ x, l < x ∧ x < r ∧ f x = 0 := by
  have h : (0 : ℝ) ∈ f '' Set.Icc l r := by
    rcases hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact intermediate_value_Icc hlr.le hf ⟨hl.le, hr.le⟩
    · exact intermediate_value_Icc' hlr.le hf ⟨hr.le, hl.le⟩
  obtain ⟨x, ⟨hxl, hxr⟩, hx⟩ := h
  refine ⟨x, lt_of_le_of_ne hxl ?_, lt_of_le_of_ne hxr ?_, hx⟩
  · rintro rfl
    rcases hs with ⟨hl, _⟩ | ⟨hl, _⟩ <;> linarith
  · rintro rfl
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;> linarith

theorem Sentinel.oneleg_two_witness : ∃ u v : ℝ, 5/4 < u ∧ u < 2 ∧ 2 < v ∧ v < 16 ∧ Sentinel.oneLevel (-2) 1 1 u = 0 ∧ Sentinel.oneLevel (-2) 1 1 v = 0 := by
  let f := Sentinel.oneLevel (-2) 1 1
  have hc : ContinuousOn f (Set.Ioi 1) := by
    have hlog : ContinuousOn Real.log (Set.Ioi (1 : ℝ)) := by
      intro x hx
      have hx' : 1 < x := hx
      exact (continuousAt_id.log (show x ≠ 0 by linarith)).continuousWithinAt
    have hsub : ContinuousOn (fun x : ℝ => 2 * (x - 1)) (Set.Ioi 1) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    exact ((continuousOn_const.add (hlog.div_const 2)).add (continuous_id.continuousOn.div_const 8)).add
      (continuousOn_const.div hsub (by intro x hx; have : 1 < x := hx; linarith))
  have h₁ : 0 < f (5/4) := by
    have hlog := Real.log_pos (show (1 : ℝ) < 5/4 by norm_num)
    norm_num [f, Sentinel.oneLevel] at ⊢
    linarith
  have h₂ : f 2 < 0 := by
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num [f, Sentinel.oneLevel] at ⊢
    linarith
  have h₃ : 0 < f 16 := by
    have hlog := Real.log_pos (show (1 : ℝ) < 16 by norm_num)
    norm_num [f, Sentinel.oneLevel] at ⊢
    linarith
  obtain ⟨u, hlu, hur, hu⟩ := witness_ivt (f := f) (show (5/4 : ℝ) < 2 by norm_num)
    (hc.mono (by intro x hx; exact lt_of_lt_of_le (by norm_num) hx.1)) (Or.inr ⟨h₁, h₂⟩)
  obtain ⟨v, hlv, hvr, hv⟩ := witness_ivt (f := f) (show (2 : ℝ) < 16 by norm_num)
    (hc.mono (by intro x hx; exact lt_of_lt_of_le (by norm_num) hx.1)) (Or.inl ⟨h₂, h₃⟩)
  exact ⟨u, v, hlu, hur, hlv, hvr, hu, hv⟩

#print axioms Sentinel.oneleg_two_witness
