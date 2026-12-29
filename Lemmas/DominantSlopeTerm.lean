module

public import Lemmas.BackgroundExp
public import Lemmas.NormalizeQExp
public import Lemmas.ExponentDominance

@[expose] public section

open Set Filter Topology Sentinel
private theorem mSlope (x b p : ℝ) (hx : 1 ≤ x) (h : x * (b^2 - 4*p^2) - 4*b*p = 0) : 0 ≤ 2*b*(2*b+p) := by
  by_contra! he
  have hbp : b*p < 0 := by nlinarith [sq_nonneg b]
  have hl : b^2-4*p^2 < 0 := by nlinarith [sq_nonneg (p+b)]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) hl.le, sq_nonneg (p+b)]

theorem Sentinel.offM_ne_zero {n : ℕ} (c μ t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (hn : background c μ t ≠ 0) : offM (background c μ t) ≠ 0 := by
  intro h
  let B := background c μ t
  let F := fun x : ℝ => Real.exp (2*x) * B x
  have hB := (background_expansions c μ t ht).1.differentiable (by simp)
  have hd (x : ℝ) : HasDerivAt (fun y => F y ^ 2) (Real.exp (2*x)^2 * (2*B x*(2*B x+deriv B x))) x := by
    convert ((((hasDerivAt_id' x).const_mul (2:ℝ)).exp.mul (hB x).hasDerivAt).pow 2) using 1
    simp [B]; ring
  have hm : MonotoneOn (fun y => F y ^ 2) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      exact mul_nonneg (sq_nonneg _) (mSlope _ _ _ (interior_subset hx) (congrFun h x))
  have hl : Tendsto F atTop (𝓝 0) := by
    let g := fun i (x : ℝ) => 2*x + (-((x-μ i)^2)/(2*t i))
    have hh (i : Fin n) : Tendsto (g i) atTop atBot := by
      refine tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot
      filter_upwards [eventually_ge_atTop (2*μ i),eventually_ge_atTop (24*t i)] with x hx hy
      have hp := ht i
      have hx0 : 0 ≤ x := by linarith
      have hs : 6*t i*x ≤ (x-μ i)^2 := by nlinarith [mul_le_mul_of_nonneg_right hy hx0, mul_le_mul_of_nonneg_right hx hx0, sq_nonneg (μ i)]
      change 2*x + _ ≤ -x
      have H : -((x-μ i)^2)/(2*t i) ≤ -3*x := (div_le_iff₀ (by positivity : 0 < 2*t i)).mpr (by nlinarith)
      linarith
    have H := tendsto_finsetSum (f := fun i x => c i * Real.exp (g i x)) (a := fun _ => (0:ℝ)) Finset.univ (fun i _ => by simpa using (Real.tendsto_exp_atBot.comp (hh i)).const_mul (c i))
    simp only [Finset.sum_const_zero] at H
    refine H.congr' (Eventually.of_forall fun x => ?_)
    simp only [F,B,background,Finset.mul_sum,g,Real.exp_add]
    exact Finset.sum_congr rfl fun i _ => by ring
  have ht0 (x : ℝ) (hx : 1 < x) : B x = 0 := by
    have H := ge_of_tendsto (hl.pow 2) (b := F x ^ 2) (by filter_upwards [eventually_ge_atTop x] with y hy; exact hm hx.le (hx.le.trans hy) hy)
    have he : F x = 0 := by nlinarith [sq_nonneg (F x)]
    exact (mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)
  obtain ⟨α,β,p,hp,he⟩ := (background_expansions c μ t ht).2.1
  obtain ⟨k,A,C,P,_,hk,hP,hf⟩ := normalize_qexp α β p (d := 0) (fun i => (hp i).2)
  have hz := qexp_independent_tail A C P hk (fun i => (hP i).1) (fun _ => 1) 1 (by
    intro x hx
    simp only [one_mul,← hf,← he]
    exact ht0 x hx)
  apply hn
  funext x
  rw [he,hf]
  exact Finset.sum_eq_zero fun i _ => (one_ne_zero (hz i)).elim
