module

public import Lemmas.SentinelDefs

@[expose] public section


theorem Sentinel.exposure_calculus (B : ℝ → ℝ) (a : ℝ) : (∀ {w x : ℝ}, 0 < w → DifferentiableAt ℝ B x → HasDerivAt (Sentinel.exposure B a w) (deriv B x - x / w * Sentinel.gauss a w x) x) ∧ (∀ {w x : ℝ}, a ≠ 0 → 0 < w → (Sentinel.exposure B a w x = 0 ↔ B x*a < 0 ∧ Sentinel.residual B a x w = 0)) := by
  constructor
  · intro w x hw hB
    have hE : HasDerivAt (fun y : ℝ => -(y^2) / (2*w) - w/8) (-(2*x) / (2*w)) x := by
      convert (((hasDerivAt_id x).pow 2).neg.div_const (2*w)).sub_const (w/8) using 1
      · funext y
        change -(y^2) / (2*w) - w/8 = -(y^2) / (2*w) - w/8
        rfl
      · change -(2*x) / (2*w) = -(2 * x^1 * 1) / (2*w)
        simp
    unfold exposure gauss
    convert hB.hasDerivAt.add (hE.exp.const_mul (a / Real.sqrt w)) using 1
    field_simp [ne_of_gt hw]
    ring
  · intro w x ha hw
    let c : ℝ := Real.exp (-(x^2)/(2*w)-w/8) / Real.sqrt w
    have hs : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
    have hc : 0 < c := div_pos (Real.exp_pos _) hs
    have hg : gauss a w x = a * c := by
      unfold gauss c
      ring
    have hG : gauss a w x ≠ 0 := by rw [hg]; exact mul_ne_zero ha hc.ne'
    have hlog : Real.log |gauss a w x| = Real.log |a| - Real.log w / 2 + (-(x^2)/(2*w)-w/8) := by
      rw [gauss, abs_mul, abs_div, abs_of_pos hs, abs_of_pos (Real.exp_pos _),
        Real.log_mul (div_ne_zero (abs_ne_zero.2 ha) hs.ne') (Real.exp_ne_zero _),
        Real.log_div (abs_ne_zero.2 ha) hs.ne', Real.log_sqrt hw.le, Real.log_exp]
    have hr (hb : B x ≠ 0) : residual B a x w = Real.log |B x| - Real.log |gauss a w x| := by
      rw [residual, Real.log_div (abs_ne_zero.2 hb) (abs_ne_zero.2 ha), hlog]
      ring
    change B x + gauss a w x = 0 ↔ _
    constructor
    · intro hz
      have hbx : B x = - gauss a w x := by linarith
      have hb : B x ≠ 0 := by simpa [hbx] using hG
      refine ⟨?_, ?_⟩
      · rw [hbx, hg]
        have hpos : 0 < a^2 * c := mul_pos (sq_pos_of_ne_zero ha) hc
        nlinarith
      · rw [hr hb, hbx, abs_neg, sub_self]
    · rintro ⟨hba, hR⟩
      have hb : B x ≠ 0 := by intro he; simp [he] at hba
      have he : Real.log |B x| = Real.log |gauss a w x| := sub_eq_zero.mp ((hr hb) ▸ hR)
      have habs : |B x| = |gauss a w x| := Real.log_injOn_pos (abs_pos.2 hb) (abs_pos.2 hG) he
      have hsq := (sq_eq_sq_iff_abs_eq_abs (B x) (gauss a w x)).2 habs
      have hzero : (B x + gauss a w x) * (B x - gauss a w x) = 0 := by nlinarith
      rcases mul_eq_zero.mp hzero with h | h
      · exact h
      · rw [sub_eq_zero.mp h, hg] at hba
        have hpos : 0 < a^2 * c := mul_pos (sq_pos_of_ne_zero ha) hc
        nlinarith
