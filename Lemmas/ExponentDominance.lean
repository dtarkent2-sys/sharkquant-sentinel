module

public import Lemmas.SentinelDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section


open Filter Topology

private theorem lower_exp_decay (a b A B : ℝ) (hlt : Sentinel.keyLT a b A B)
    (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => p.eval x * Real.exp (a*x^2+b*x-(A*x^2+B*x))) atTop (𝓝 0) := by
  obtain ⟨c, hc, hbound⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ x : ℝ in atTop, a*x^2+b*x-(A*x^2+B*x) ≤ -c*x := by
    rcases hlt with ha | ⟨rfl, hb⟩
    · refine ⟨1, zero_lt_one, ?_⟩
      have hd := sub_pos.mpr ha
      filter_upwards [eventually_ge_atTop ((b-B+1)/(A-a)), eventually_ge_atTop (0 : ℝ)] with x hx hx0
      have hx' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hx) hx0
      linarith
    · refine ⟨B-b, sub_pos.mpr hb, Eventually.of_forall fun x => ?_⟩
      exact le_of_eq (by ring)
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simpa only [Polynomial.eval_add, add_mul, add_zero] using ihp.add ihq
  | monomial n d =>
    have hmajor : Tendsto (fun x : ℝ => x^n * Real.exp (-c*x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) c hc
    have hsmall : Tendsto (fun x : ℝ => x^n * Real.exp (a*x^2+b*x-(A*x^2+B*x))) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hmajor
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        exact mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le
      · filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with x h hx
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (pow_nonneg hx _)
    simpa only [Polynomial.eval_monomial, mul_assoc, mul_zero] using hsmall.const_mul d

private theorem leading_not_zero (p : Polynomial ℝ) (hp : p ≠ 0) (d : ℝ) (hd : d ≠ 0)
    (h : Tendsto (fun x : ℝ => d * p.eval x) atTop (𝓝 0)) : False := by
  have hlead := p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (Polynomial.X ^ p.natDegree)
    (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hp])
  have h₁ : Tendsto (fun x : ℝ => d * p.eval x / x^p.natDegree) atTop (𝓝 (d * p.leadingCoeff)) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.leadingCoeff_X_pow, div_one,
      mul_div_assoc] using hlead.const_mul d
  have h₂ : Tendsto (fun x : ℝ => d * p.eval x / x^p.natDegree) atTop (𝓝 0) := by
    simpa only [inv_pow, div_eq_mul_inv, zero_mul] using
      h.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow p.natDegree)
  exact (mul_ne_zero hd (Polynomial.leadingCoeff_ne_zero.mpr hp)) (tendsto_nhds_unique h₁ h₂)

theorem Sentinel.qexp_independent_tail {k : ℕ} (α β : Fin k → ℝ) (p : Fin k → Polynomial ℝ) (hk : Function.Injective (fun i => (α i, β i))) (hp : ∀ i, p i ≠ 0) (b : Fin k → ℝ) (r : ℝ) (h : ∀ x > r, (∑ i, b i * Sentinel.qexp (α i) (β i) (p i) x) = 0) : ∀ i, b i = 0 := by
  classical
  intro i
  by_contra hi
  let s := Finset.univ.filter fun j => b j ≠ 0
  obtain ⟨u, hu, hα⟩ := s.exists_max_image α ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let t := s.filter fun j => α j = α u
  obtain ⟨m, hm, hβ⟩ := t.exists_max_image β ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨hms, hmu⟩ := Finset.mem_filter.mp hm
  have hbm : b m ≠ 0 := (Finset.mem_filter.mp hms).2
  let f := fun (j : Fin k) (x : ℝ) =>
    b j * Sentinel.qexp (α j) (β j) (p j) x / Real.exp (α m*x^2+β m*x)
  have hf : ∀ j ∈ Finset.univ.erase m, Tendsto (f j) atTop (𝓝 0) := by
    intro j hj
    by_cases hbj : b j = 0
    · simpa only [f, hbj, zero_mul, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
    have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩
    have hlt : Sentinel.keyLT (α j) (β j) (α m) (β m) := by
      rcases (hα j hjs).lt_or_eq with ha | ha
      · exact Or.inl (ha.trans_eq hmu.symm)
      have he := ha.trans hmu.symm
      refine Or.inr ⟨he, (hβ j (Finset.mem_filter.mpr ⟨hjs, ha⟩)).lt_of_ne ?_⟩
      intro hb
      exact (Finset.mem_erase.mp hj).1 (hk (Prod.ext he hb))
    simpa only [f, Sentinel.qexp, mul_div_assoc, Real.exp_sub, mul_zero] using
      (lower_exp_decay _ _ _ _ hlt (p j)).const_mul (b j)
  have hs : Tendsto (fun x => -(∑ j ∈ Finset.univ.erase m, f j x)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, neg_zero] using
      (tendsto_finsetSum (f := f) (a := fun _ => (0 : ℝ)) (Finset.univ.erase m) hf).neg
  apply leading_not_zero (p m) (hp m) (b m) hbm
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop r] with x hx
  have hsum : (∑ j, f j x) = 0 := by
    simp only [f, div_eq_mul_inv, ← Finset.sum_mul, h x hx, zero_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m)] at hsum
  have hfm : f m x = b m * (p m).eval x := by
    simp only [f, Sentinel.qexp, ← mul_assoc, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  rw [hfm, add_comm] at hsum
  exact neg_eq_of_add_eq_zero_left hsum
