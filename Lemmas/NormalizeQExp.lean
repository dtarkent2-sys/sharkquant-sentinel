module

public import Lemmas.SentinelDefs
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

open Finset Sentinel

theorem Sentinel.normalize_qexp {m d : ℕ} (α β : Fin m → ℝ) (p : Fin m → Polynomial ℝ) (hd : ∀ i, (p i).natDegree ≤ d) : ∃ (k : ℕ) (A C : Fin k → ℝ) (P : Fin k → Polynomial ℝ), k ≤ m ∧ Function.Injective (fun i => (A i, C i)) ∧ (∀ i, P i ≠ 0 ∧ (P i).natDegree ≤ d ∧ ∃ a, A i = α a ∧ C i = β a) ∧ (∀ x, (∑ i, Sentinel.qexp (α i) (β i) (p i) x) = ∑ i, Sentinel.qexp (A i) (C i) (P i) x) := by
  classical
  let f := fun i => (α i, β i)
  let s := univ.image f
  let P := fun z => ∑ i with f i = z, p i
  let t := s.filter fun z => P z ≠ 0
  let e := t.equivFin.symm
  refine ⟨t.card, fun i => (e i).val.1, fun i => (e i).val.2, fun i => P (e i).val, ?_, ?_, ?_, ?_⟩
  · exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
  · exact fun i j h => e.injective (Subtype.ext h)
  · intro i
    obtain ⟨hs, hp⟩ := mem_filter.mp (e i).property
    obtain ⟨a, _, ha⟩ := mem_image.mp hs
    exact ⟨hp, Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => hd j), a, congrArg Prod.fst ha.symm, congrArg Prod.snd ha.symm⟩
  · intro x
    let g := fun z : ℝ × ℝ => qexp z.1 z.2 (P z) x
    have hmap : ∀ i ∈ univ, f i ∈ s := fun i hi => mem_image_of_mem f hi
    rw [← sum_fiberwise_of_maps_to hmap]
    calc
      _ = ∑ z ∈ s, g z := by
        apply sum_congr rfl
        intro z _
        simp only [g, qexp, P, Polynomial.eval_finsetSum, sum_mul]
        apply sum_congr rfl
        intro i hi
        have he := (mem_filter.mp hi).2
        rw [show α i = z.1 from congrArg Prod.fst he, show β i = z.2 from congrArg Prod.snd he]
      _ = ∑ z ∈ t, g z := by
        symm
        apply sum_subset (filter_subset _ _)
        intro z hz hn
        have h : P z = 0 := by by_contra h; exact hn (mem_filter.mpr ⟨hz,h⟩)
        simp [g, qexp, h]
      _ = ∑ z : t, g z := (sum_coe_sort t g).symm
      _ = _ := (Equiv.sum_comp e (fun z : t => g z)).symm
