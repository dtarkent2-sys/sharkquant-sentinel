module

public import Lemmas.BackgroundExp
public import Lemmas.ZeroBudget

@[expose] public section

open Set Sentinel

theorem Sentinel.slice_zeros {n : ℕ} (c μ t : Fin n → ℝ) (a w : ℝ) (ht : ∀ i, 0 < t i) (hw : 0 < w) (hn : exposure (background c μ t) a w ≠ 0) : (zeros (exposure (background c μ t) a w)).Finite := by
  let C : Fin (n+1) → ℝ := Fin.cons (a / Real.sqrt w * Real.exp (-(w/8))) c
  let M : Fin (n+1) → ℝ := Fin.cons (0:ℝ) μ
  let T : Fin (n+1) → ℝ := Fin.cons w t
  have ht' : ∀ i, 0 < T i := by intro i; cases i using Fin.cases <;> simp [T,ht,hw]
  have he : exposure (background c μ t) a w = background C M T := by
    funext x
    simp only [exposure,background,Fin.sum_univ_succ,C,M,T,Fin.cons_zero,Fin.cons_succ,sub_zero]
    rw [sub_eq_add_neg (-(x^2)/(2*w)),Real.exp_add]
    ring
  obtain ⟨α,β,p,hp,h⟩ := (background_expansions C M T ht').2.1
  rw [he,funext h] at hn ⊢
  exact (qexp_zero_budget α β p (d := 0) (fun i => (hp i).2) hn).1

theorem Sentinel.flip_finite {n : ℕ} (c μ t : Fin n → ℝ) (a L R w : ℝ) (ht : ∀ i, 0 < t i) (hw : 0 < w) : (flips L R (exposure (background c μ t) a w)).Finite := by
  by_cases h : exposure (background c μ t) a w = 0
  · rw [h]
    apply (finite_empty : (∅ : Set ℝ).Finite).subset
    rintro x ⟨_,_,ε,hε,hs⟩
    have := hs (x-ε/2) (x+ε/2) (by linarith) (by linarith) (by linarith) (by linarith)
    simp at this
  exact (slice_zeros c μ t a w ht hw h).subset fun x hx => hx.2.1
