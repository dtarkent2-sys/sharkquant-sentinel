module

public import Lemmas.SentinelDefs
public import Lemmas.FiniteGaps

@[expose] public section


open Set
namespace Sentinel

theorem distinct_rolle_charge (U W A V : ℝ → ℝ) (hu : Differentiable ℝ U) (hw : Differentiable ℝ W) (h : ∀ x, W x * deriv U x - deriv W x * U x = A x * V x) {kw ka kv : ℕ} (hW : Sentinel.boundedZeros W kw) (hA : Sentinel.boundedZeros A ka) (hV : Sentinel.boundedZeros V kv) : Sentinel.boundedZeros U (kv+ka+kw+1) := by
  classical
  let S := zeros U
  let C := zeros W
  let R := zeros A ∪ zeros V
  let X := S \ C
  let H := (C \ S) ∪ R
  have hfC : C.Finite := hW.1
  have hfCS : (C \ S).Finite := hfC.sdiff
  have hfSC : (S ∩ C).Finite := hfC.inter_of_right S
  have hfR : R.Finite := hA.1.union hV.1
  have hfH : H.Finite := hfCS.union hfR
  have hR {z : ℝ} (hp : A z * V z = 0) : z ∈ R := mul_eq_zero.mp hp
  have hgap : ∀ x ∈ X, ∀ y ∈ X, x < y → x ≠ y → (Ioo x y ∩ H).Nonempty := by
    intro x hx y hy hxy _
    by_cases hcut : (Ioo x y ∩ C).Nonempty
    · obtain ⟨z, hz, hzC⟩ := hcut
      refine ⟨z, hz, ?_⟩
      by_cases hzS : z ∈ S
      · have hzU : U z = 0 := hzS
        have hzW : W z = 0 := hzC
        exact Or.inr (hR (by simpa only [hzW, hzU, zero_mul, mul_zero, sub_zero] using (h z).symm))
      · exact Or.inl ⟨hzC, hzS⟩
    · have hWseg : ∀ z ∈ Icc x y, W z ≠ 0 := by
        intro z hz
        rcases lt_or_eq_of_le hz.1 with hxz | rfl
        · rcases lt_or_eq_of_le hz.2 with hzy | rfl
          · exact fun hzW => hcut ⟨z, ⟨hxz, hzy⟩, hzW⟩
          · exact hy.2
        · exact hx.2
      have hcon : ContinuousOn (U / W) (Icc x y) :=
        hu.continuous.continuousOn.div hw.continuous.continuousOn hWseg
      have hxU : U x = 0 := hx.1
      have hyU : U y = 0 := hy.1
      obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hxy hcon
        (by simp only [Pi.div_apply, hxU, hyU, zero_div])
      have hzW := hWseg z ⟨hz.1.le, hz.2.le⟩
      rw [((hu z).hasDerivAt.div (hw z).hasDerivAt hzW).deriv] at hz0
      have hnum := (div_eq_zero_iff.mp hz0).resolve_right (pow_ne_zero 2 hzW)
      refine ⟨z, hz, Or.inr (hR ?_)⟩
      rw [← h z]
      calc
        W z * deriv U z - deriv W z * U z = deriv U z * W z - U z * deriv W z := by ring
        _ = 0 := hnum
  have hX : X.Finite ∧ X.ncard ≤ H.ncard + 1 := by
    simpa only [Set.image_id'] using
      ordered_image_bound X H (fun z => z) H.ncard hfH le_rfl hgap
  have hpartS : X ∪ (S ∩ C) = S := Set.sdiff_union_inter S C
  have hpartC : (C \ S) ∪ (C ∩ S) = C := Set.sdiff_union_inter C S
  have hdisC : Disjoint (C \ S) (C ∩ S) := Set.disjoint_left.mpr fun _ hz ht => hz.2 ht.2
  have hcountC : (C \ S).ncard + (S ∩ C).ncard = C.ncard := by
    rw [Set.inter_comm S C, ← Set.ncard_union_eq hdisC hfCS (hfC.inter_of_left S), hpartC]
  change S.Finite ∧ S.ncard ≤ _
  refine ⟨?_, ?_⟩
  · rw [← hpartS]
    exact hX.1.union hfSC
  rw [← hpartS]
  have h1 := Set.ncard_union_le X (S ∩ C)
  have h2 : H.ncard ≤ (C \ S).ncard + R.ncard := Set.ncard_union_le _ _
  have h3 : R.ncard ≤ (zeros A).ncard + (zeros V).ncard := Set.ncard_union_le _ _
  have h4 : C.ncard ≤ kw := hW.2
  have h5 := hA.2
  have h6 := hV.2
  have h7 := hX.2
  omega

end Sentinel
