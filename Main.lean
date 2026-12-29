module

public import Lemmas.SentinelAssembly
public import Lemmas.OneLegAssembly

@[expose] public section

open Set Sentinel

theorem Sentinel.sentinelBifurcation {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ) (ht : ∀ i, 0 < t i) (ha : a ≠ 0) (hLR : L < R) : let B := background c μ t; let E := events B a L R; interiorEvents B a L R = centeredEvents B a L R ∪ offCenterEvents B a L R ∧ E.Finite ∧ E.ncard ≤ eventBudget n ∧ (∀ w : ℝ, 0 < w → (flips L R (exposure B a w)).Finite) ∧ (∀ u v : ℝ, 0 < u → 0 < v → Disjoint (uIcc u v) E → flipCount B a L R u = flipCount B a L R v) ∧ (∀ lo hi : ℝ, 0 < lo → lo ≤ hi → ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Icc lo hi ∧ S.card ≤ 2 * (E ∩ Icc lo hi).ncard + 1 ∧ (∀ w ∈ Icc lo hi, ∃ s ∈ S, (s = w ∨ Disjoint (uIcc w s) E) ∧ flipCount B a L R w = flipCount B a L R s) ∧ (flipCount B a L R '' Icc lo hi) = (flipCount B a L R '' (↑S : Set ℝ))) := sentinel_assembly c μ t a L R ht ha hLR

theorem Sentinel.oneLegInteriorSharp : (∀ (c μ t : Fin 1 → ℝ) (a L R : ℝ), (∀ i, 0 < t i) → a ≠ 0 → L < R → (interiorEvents (background c μ t) a L R).Finite ∧ (interiorEvents (background c μ t) a L R).ncard ≤ 2) ∧ (∃ (c μ t : Fin 1 → ℝ) (a L R : ℝ), (∀ i, 0 < t i) ∧ a ≠ 0 ∧ L < R ∧ (interiorEvents (background c μ t) a L R).ncard = 2) := oneleg_assembly
