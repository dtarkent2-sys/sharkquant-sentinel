module

public import Lemmas.NormalizeQExp
public import Lemmas.WronskianNonzero
public import Lemmas.DistinctRolle
public import Lemmas.BudgetArithmetic

@[expose] public section

namespace Sentinel
private theorem wrDup (fs : List (ℝ → ℝ)) (g : ℝ → ℝ) (hg : g ∈ fs) (x : ℝ) : wronskian (fs ++ [g]) x = 0 := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
  let a : Fin (fs ++ [g]).length := ⟨i.val, by simp⟩
  let b : Fin (fs ++ [g]).length := ⟨fs.length, by simp⟩
  have h : a ≠ b := fun e => i.isLt.ne (congrArg Fin.val e)
  apply Matrix.det_zero_of_column_eq h
  intro r
  have ha : (fs ++ [g]).get a = g := by
    simp only [List.get_eq_getElem,a,List.getElem_append_left i.isLt]
    exact hi
  have hb : (fs ++ [g]).get b = g := by simp [b,List.getElem_append_right]
  simp only [Matrix.of_apply,ha,hb]

theorem qexp_zero_budget {m d : ℕ} (α β : Fin m → ℝ) (p : Fin m → Polynomial ℝ) (hd : ∀ i, (p i).natDegree ≤ d) (hn : (fun x => ∑ i, qexp (α i) (β i) (p i) x) ≠ 0) : boundedZeros (fun x => ∑ i, qexp (α i) (β i) (p i) x) (zeroBudget m d) := by
  classical
  obtain ⟨k,A,C,P,hkm,hk,hP,he⟩ := normalize_qexp α β p hd
  rw [funext he] at hn ⊢
  cases k with
  | zero => exact False.elim (hn (by funext; simp))
  | succ k =>
    let f := fun i => qexp (A i) (C i) (P i)
    let G := fun x => ∑ i, f i x
    let T := fun n => (List.ofFn f).take n
    let U := fun n => wronskian (T n ++ [G])
    let D := fun n => n*d+n*(n-1)/2
    let S := fun n => ∑ i ∈ Finset.range n, D i
    have hf : ∀ i, ContDiff ℝ ⊤ (f i) := fun i => qexp_contDiff _ _ _
    have hg : ContDiff ℝ ⊤ G := ContDiff.sum (fun i _ => hf i)
    have hW (n) (hn : n ≤ k+1) : boundedZeros (wronskian (T n)) (D n) :=
      wronskian_prefix_bound A C P (fun i => ⟨(hP i).1,(hP i).2.1⟩) hk n hn
    have heq : U k = wronskian (T (k+1)) := by
      funext x
      have hw := wrLin (T k) f hf (fun _ => 1) x
      simp only [one_mul] at hw
      change wronskian (T k ++ [G]) x = _
      rw [hw, Finset.sum_eq_single (Fin.last k)]
      · simp only [T, wrTake f (Nat.lt_succ_self k)]; rfl
      · intro i _ hi
        apply wrDup
        have hi' : i.val < k := Fin.lt_last_iff_ne_last.mpr hi
        exact List.mem_iff_get.mpr ⟨⟨i.val, by simp [T,hi']⟩, by simp only [T,List.get_eq_getElem,List.getElem_take,List.getElem_ofFn]⟩
      · simp
    have step (n : ℕ) : S (n+1) = S n + D n := Finset.sum_range_succ D n
    have H (n : ℕ) (hn : n ≤ k) : (zeros (U n)).Finite ∧ (zeros (U n)).ncard + n + 2*S n + D n ≤ zeroBudget m d := by
      induction hn using Nat.decreasingInduction with
      | self =>
        rw [heq]
        obtain ⟨ha,hb⟩ := hW (k+1) le_rfl
        refine ⟨ha, ?_⟩
        have hsm : S (k+1+1) ≤ S (m+1) := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        rw [step (k+1),step k] at hsm
        rw [wronskian_budget_sum]
        change _ ≤ m + 2*S (m+1)
        omega
      | of_succ n hn ih =>
        have ht : T (n+1) = T n ++ [f ⟨n,by omega⟩] := wrTake f (by omega)
        have hT := wrSmooth f hf n
        have ha := hW n (by omega)
        have hw := hW (n+1) (by omega)
        rw [ht] at hw
        have hv : boundedZeros (U (n+1)) (zeros (U (n+1))).ncard := ⟨ih.1,le_rfl⟩
        have hr := distinct_rolle_charge (U n) _ _ (U (n+1)) (wrDiff _ hT hg) (wrDiff _ hT (hf ⟨n,by omega⟩)) (by
          intro x
          simp only [U,ht,List.append_assoc,List.singleton_append]
          exact wronskian_rolle_identity _ _ _ hT (hf _) hg x (ha.1.countable.dense_compl ℝ x)) hw ha hv
        refine ⟨hr.1, ?_⟩
        have hl := ih.2
        rw [step] at hl
        have := hr.2
        omega
    simpa [U,T,wrOne,S,D,G,f,boundedZeros] using H 0 (Nat.zero_le k)
end Sentinel
