module

public import Lemmas.ExposureCalculus

@[expose] public section


open Set

private theorem oneleg_quad (μ t w x : ℝ) (ht : 0 < t) (hw : 0 < w)
    (hst : (w-t)*x = μ*w) :
    -((x-μ)^2)/(2*t) + x^2/(2*w) = μ^2/(2*(w-t)) := by
  by_cases hwt : w = t
  · subst w
    have hμ : μ = 0 := by
      have h : μ * t = 0 := by simpa using hst.symm
      exact (mul_eq_zero.mp h).resolve_right ht.ne'
    simp [hμ, neg_div]
  · have hxt : x = μ*w/(w-t) := (eq_div_iff (sub_ne_zero.mpr hwt)).2 (by linarith)
    rw [hxt]
    field_simp [ht.ne', hw.ne', sub_ne_zero.mpr hwt]
    ring

theorem Sentinel.oneleg_level_equivalence (c μ t a L R : ℝ) (ht : 0 < t) (ha : a ≠ 0) : (let E := Sentinel.interiorEvents (Sentinel.background (fun _ : Fin 1 => c) (fun _ => μ) (fun _ => t)) a L R; (∀ w ∈ E, 0 < w ∧ c*a < 0 ∧ (μ = 0 ∨ w ≠ t) ∧ Sentinel.oneLevel (Real.log (|c/a|)) μ t w = 0) ∧ (∀ w, 0 < w → w ≠ t → c*a < 0 → μ*w/(w-t) ∈ Set.Ioo L R → Sentinel.oneLevel (Real.log (|c/a|)) μ t w = 0 → w ∈ E)) := by
  let B := Sentinel.background (fun _ : Fin 1 => c) (fun _ => μ) (fun _ => t)
  let q : ℝ → ℝ := fun x => -((x-μ)^2)/(2*t)
  have hB (x : ℝ) : B x = c * Real.exp (q x) := by
    simp [B, q, Sentinel.background]
  have hBd (x : ℝ) : HasDerivAt B (-((x-μ)/t) * B x) x := by
    have hq := ((((hasDerivAt_id x).sub_const μ).pow 2).neg).div_const (2*t)
    have h' := hq.exp.const_mul c
    convert h' using 1
    · funext y
      exact hB y
    · rw [hB]
      dsimp [q, id]
      ring
  have hsign (x : ℝ) : B x * a < 0 ↔ c * a < 0 := by
    rw [hB x, mul_right_comm]
    exact ⟨fun h => neg_of_mul_neg_left h (Real.exp_nonneg _),
      fun h => mul_neg_of_neg_of_pos h (Real.exp_pos _)⟩
  have hres (w x : ℝ) (hw : 0 < w) (hc : c*a < 0) (hst : (w-t)*x = μ*w) :
      Sentinel.residual B a x w = Sentinel.oneLevel (Real.log (|c/a|)) μ t w := by
    have hc₀ : c ≠ 0 := by rintro rfl; simp at hc
    have hlog : Real.log (|B x|/|a|) = Real.log (|c/a|) + q x := by
      rw [hB, abs_mul, abs_of_pos (Real.exp_pos _), mul_div_right_comm, ← abs_div,
        Real.log_mul (abs_ne_zero.mpr (div_ne_zero hc₀ ha)) (Real.exp_ne_zero _), Real.log_exp]
    have hquad := oneleg_quad μ t w x ht hw hst
    unfold Sentinel.residual Sentinel.oneLevel
    rw [hlog]
    change q x + x^2/(2*w) = _ at hquad
    linarith
  have hstation (w x : ℝ) (hw : 0 < w) (hz : Sentinel.exposure B a w x = 0)
      (hs : B x * a < 0) : deriv (Sentinel.exposure B a w) x = 0 ↔ (w-t)*x = μ*w := by
    have hG : Sentinel.gauss a w x = -B x := by
      change B x + Sentinel.gauss a w x = 0 at hz
      linarith
    have hB₀ : B x ≠ 0 := by intro h; rw [h, zero_mul] at hs; exact (lt_irrefl 0) hs
    have hd := ((Sentinel.exposure_calculus B a).1 hw (hBd x).differentiableAt).deriv
    have he : x/w - (x-μ)/t = (μ*w - (w-t)*x)/(w*t) := by
      field_simp [ht.ne', hw.ne']
      ring
    rw [hd, (hBd x).deriv, hG, show -((x-μ)/t)*B x - x/w * -B x = B x * (x/w - (x-μ)/t) by ring,
      he, mul_eq_zero, or_iff_right hB₀, div_eq_zero_iff, or_iff_left (mul_ne_zero hw.ne' ht.ne')]
    constructor <;> intro h <;> linarith
  change (∀ w ∈ Sentinel.interiorEvents B a L R, _) ∧ (∀ w, _)
  constructor
  · intro w hw
    obtain ⟨hw₀, x, _, h0, hd⟩ := hw
    obtain ⟨hs, hr⟩ := ((Sentinel.exposure_calculus B a).2 ha hw₀).1 h0
    have hc := (hsign x).1 hs
    have hst := (hstation w x hw₀ h0 hs).1 hd
    refine ⟨hw₀, hc, ?_, (hres w x hw₀ hc hst).symm.trans hr⟩
    by_cases h : w = t
    · left
      subst w
      have h' : μ*t = 0 := by simpa using hst.symm
      exact (mul_eq_zero.mp h').resolve_right ht.ne'
    · exact Or.inr h
  · intro w hw hwt hc hx hlevel
    let x := μ*w/(w-t)
    have hst : (w-t)*x = μ*w := by
      dsimp [x]
      rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hwt)]
    have hs := (hsign x).2 hc
    have h0 := ((Sentinel.exposure_calculus B a).2 ha hw).2 ⟨hs, (hres w x hw hc hst).trans hlevel⟩
    exact ⟨hw, x, hx, h0, (hstation w x hw h0 hs).2 hst⟩

#print axioms Sentinel.oneleg_level_equivalence
