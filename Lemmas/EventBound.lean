module

public import Lemmas.OffCenterBound
public import Lemmas.FixedSpot
public import Lemmas.InteriorSplit

@[expose] public section

open Sentinel Set
theorem Sentinel.event_bound {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ) (ht : ∀ i, 0 < t i) (ha : a ≠ 0) : (let E := events (background c μ t) a L R; E.Finite ∧ E.ncard ≤ eventBudget n) := by
  dsimp only [events]
  rw [interior_split _ _ _ _ ha ((background_expansions c μ t ht).1.differentiable (by simp))]
  obtain ⟨⟨hb,hb'⟩,⟨hc,hc'⟩⟩ := fixed_event_bounds (background c μ t) a L R ha
  obtain ⟨ho,ho'⟩ := offcenter_bound c μ t a L R ht
  refine ⟨(hc.union ho).union hb, (ncard_union_le _ _).trans ?_⟩
  apply le_trans (Nat.add_le_add ((ncard_union_le _ _).trans (Nat.add_le_add hc' ho')) hb')
  unfold eventBudget
  omega
