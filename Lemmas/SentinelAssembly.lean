module

public import Lemmas.EventBound
public import Lemmas.FlipFinite
public import Lemmas.EventFreeConstancy
public import Lemmas.RepresentativeGrid

@[expose] public section

open Set
namespace Sentinel
theorem sentinel_assembly {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ) (ht : ∀ i, 0 < t i) (ha : a ≠ 0) (hLR : L < R) : let B := background c μ t; let E := events B a L R; interiorEvents B a L R = centeredEvents B a L R ∪ offCenterEvents B a L R ∧ E.Finite ∧ E.ncard ≤ eventBudget n ∧ (∀ w : ℝ, 0 < w → (flips L R (exposure B a w)).Finite) ∧ (∀ u v : ℝ, 0 < u → 0 < v → Disjoint (uIcc u v) E → flipCount B a L R u = flipCount B a L R v) ∧ (∀ lo hi : ℝ, 0 < lo → lo ≤ hi → ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Icc lo hi ∧ S.card ≤ 2 * (E ∩ Icc lo hi).ncard + 1 ∧ (∀ w ∈ Icc lo hi, ∃ s ∈ S, (s = w ∨ Disjoint (uIcc w s) E) ∧ flipCount B a L R w = flipCount B a L R s) ∧ (flipCount B a L R '' Icc lo hi) = (flipCount B a L R '' (↑S : Set ℝ))) := by
  dsimp only
  have hB : Differentiable ℝ (background c μ t) := (background_expansions c μ t ht).1.differentiable (by simp)
  have hev := event_bound c μ t a L R ht ha
  refine ⟨interior_split _ a L R ha hB, hev.1, hev.2, fun w hw => flip_finite c μ t a L R w ht hw, event_free_flip_count c μ t a L R ht hLR, ?_⟩
  intro lo hi hlo _
  refine representative_grid _ _ lo hi hev.1 ?_
  intro u hu v hv huv
  exact event_free_flip_count c μ t a L R ht hLR u v (hlo.trans_le hu.1) (hlo.trans_le hv.1) huv
end Sentinel
