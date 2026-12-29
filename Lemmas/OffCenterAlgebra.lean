module

public import Lemmas.SentinelDefs

@[expose] public section


theorem Sentinel.offcenter_derivatives (B : ℝ → ℝ) (a x : ℝ) (hB : DifferentiableAt ℝ B x) (hP : DifferentiableAt ℝ (deriv B) x) (hx : x ≠ 0) (hp : deriv B x ≠ 0) (ha : B x * a < 0) (hw : 0 < Sentinel.candidateVariance B x) : HasDerivAt (Sentinel.candidateVariance B) (Sentinel.offN B x / (deriv B x)^2) x ∧ HasDerivAt (fun y => Sentinel.residual B a y (Sentinel.candidateVariance B y)) ((Sentinel.offN B x / (deriv B x)^2) * (Sentinel.offM B x / (8*x*(B x)^2))) x := by
  have hb : B x ≠ 0 := by intro h; simp [h] at ha
  have hA : a ≠ 0 := by intro h; simp [h] at ha
  let v := candidateVariance B x
  let d := offN B x / (deriv B x)^2
  have hv : v ≠ 0 := hw.ne'
  have hI : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hV : HasDerivAt (candidateVariance B) d x := by
    convert (hI.neg.mul hB.hasDerivAt).div hP.hasDerivAt hp using 1
    · rfl
    · change d = ((-1 * B x + (-x) * deriv B x) * deriv B x - ((-x) * B x) * deriv (deriv B) x) / (deriv B x)^2
      unfold d offN
      ring
  refine ⟨hV, ?_⟩
  have hL : HasDerivAt (fun y => Real.log (|B y| / |a|)) (deriv B x / B x) x := by
    simp only [← abs_div, Real.log_abs]
    convert (hB.hasDerivAt.div_const a).log (div_ne_zero hb hA) using 1
    field_simp [hb, hA]
  have hS : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    convert hI.pow 2 using 1
    norm_num
  have hQ := hS.div (hV.const_mul 2) (mul_ne_zero (by norm_num) hv)
  have hR := ((hL.add (hV.log hv |>.div_const 2)).add hQ).add (hV.div_const 8)
  have hCancel : deriv B x / B x + x/v = 0 := by
    unfold v candidateVariance
    field_simp [hb, hp, hx]
    ring
  have hCoeff : 1/(2*v) - x^2/(2*v^2) + 1/8 = offM B x / (8*x*(B x)^2) := by
    unfold v candidateVariance offM
    field_simp [hb, hp, hx]
    ring
  change HasDerivAt (fun y => residual B a y (candidateVariance B y)) (d * (offM B x / (8*x*(B x)^2))) x
  convert hR using 1
  · rfl
  · rw [← hCoeff]
    calc
      _ = (deriv B x / B x + x/v) + d * (1/(2*v) - x^2/(2*v^2) + 1/8) := by rw [hCancel, zero_add]
      _ = _ := by field_simp [hv, hb]; ring
