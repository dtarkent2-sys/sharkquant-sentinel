module

public import Lemmas.SentinelDefs

@[expose] public section

open scoped BigOperators
namespace Sentinel

private theorem cubic_budget (m : ℕ) : 3 * (∑ j ∈ Finset.range (m+1), j*(j-1)) = (m-1)*m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases m with
    | zero => norm_num
    | succ k => simp only [Nat.succ_sub_one]; ring

theorem wronskian_budget_sum (m d : ℕ) : zeroBudget m d = m + 2 * (∑ j ∈ Finset.range (m+1), (j*d+j*(j-1)/2)) := by
  have hc : ((m-1)*m*(m+1))/3 = ∑ j ∈ Finset.range (m+1), j*(j-1) := by
    have h := cubic_budget m
    omega
  have hlin : 2 * (∑ j ∈ Finset.range (m+1), j*d) = d*m*(m+1) := by
    rw [← Finset.sum_mul]
    have h := Finset.sum_range_id_mul_two (m+1)
    simp only [Nat.add_sub_cancel] at h
    calc
      _ = ((∑ j ∈ Finset.range (m+1), j) * 2) * d := by ring
      _ = _ := by rw [h]; ring
  have hquad : 2 * (∑ j ∈ Finset.range (m+1), j*(j-1)/2) = ∑ j ∈ Finset.range (m+1), j*(j-1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_range_id, Nat.mul_comm 2]
    exact Finset.sum_range_id_mul_two j
  rw [zeroBudget, hc, Finset.sum_add_distrib, ← hlin, ← hquad]
  omega
end Sentinel
