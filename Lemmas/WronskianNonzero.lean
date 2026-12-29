module

public import Lemmas.WronskianIdentity
public import Lemmas.ExponentDominance
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

open Set Filter Matrix
namespace Sentinel

theorem wrLin {k : ℕ} (fs : List (ℝ → ℝ)) (f : Fin k → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ⊤ (f i)) (b : Fin k → ℝ) (x : ℝ) :
    wronskian (fs ++ [fun y => ∑ i, b i * f i y]) x = ∑ i, b i * wronskian (fs ++ [f i]) x := by
  let n := fs.length
  let J := fun g : ℝ → ℝ => fun i : Fin (n+1) => iteratedDeriv i.val g x
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => J ((fs[j.val]?).getD 0) i
  let D : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun v => (A.updateCol (Fin.last n) v).det
    map_add' := fun u v => det_updateCol_add _ _ _ _
    map_smul' := fun c v => det_updateCol_smul _ _ _ _ }
  have hd (g : ℝ → ℝ) : wronskian (fs ++ [g]) x = D (J g) := by
    let e : Fin (n+1) ≃ Fin (fs ++ [g]).length := finCongr (by simp [n])
    unfold wronskian
    rw [← det_submatrix_equiv_self e]
    change _ = (A.updateCol (Fin.last n) (J g)).det
    congr 1
    ext i j
    simp only [submatrix_apply, of_apply, List.get_eq_getElem, e, finCongr_apply, Fin.val_cast]
    by_cases h : j = Fin.last n
    · subst j
      rw [updateCol_self, List.getElem_append_right (show fs.length ≤ (Fin.last n).val from le_rfl)]
      simp [n,J]
    · have hj : j.val < fs.length := by change j.val < n; exact (Fin.lt_last_iff_ne_last.mpr h)
      rw [updateCol_ne h, List.getElem_append_left hj]
      simp [A,J,List.getElem?_eq_getElem hj]
  have he : J (fun y => ∑ i, b i * f i y) = ∑ i, b i • J (f i) := by
    funext r
    simp only [J, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [iteratedDeriv_fun_sum (f := fun i y => b i * f i y) (fun i _ => (contDiff_const.mul (hf i)).contDiffAt.of_le le_top)]
    exact Finset.sum_congr rfl fun i _ => iteratedDeriv_const_mul _ ((hf i).contDiffAt.of_le le_top)
  simp only [hd, he, map_sum, map_smul, smul_eq_mul]

theorem wrOne (g : ℝ → ℝ) : wronskian [g] = g := by
  funext x
  unfold wronskian
  rw [Matrix.det_fin_one]
  simp

theorem wrTake {k : ℕ} (f : Fin k → ℝ → ℝ) {i : ℕ} (hi : i < k) : (List.ofFn f).take (i+1) = (List.ofFn f).take i ++ [f ⟨i,hi⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa), List.getElem_ofFn]

theorem wrSmooth {k : ℕ} (f : Fin k → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ⊤ (f i)) (j : ℕ) : ∀ h ∈ (List.ofFn f).take j, ContDiff ℝ ⊤ h := by
  intro h hh
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hh)
  exact hf i

theorem wrDiff (fs : List (ℝ → ℝ)) (hs : ∀ h ∈ fs, ContDiff ℝ ⊤ h) {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) : Differentiable ℝ (wronskian (fs ++ [g])) := by
  apply ContDiff.differentiable _ (show (⊤ : WithTop ℕ∞) ≠ 0 by simp)
  apply contDiff_wronskian
  simp only [List.mem_append, List.mem_singleton]
  rintro h (hh|rfl)
  · exact hs h hh
  · exact hg

theorem wronskian_prefix_bound {k d : ℕ} (α β : Fin k → ℝ) (p : Fin k → Polynomial ℝ) (hd : ∀ i, p i ≠ 0 ∧ (p i).natDegree ≤ d) (hk : Function.Injective (fun i => (α i, β i))) (j : ℕ) (hj : j ≤ k) : boundedZeros (wronskian ((List.ofFn (fun i => qexp (α i) (β i) (p i))).take j)) (j*d+j*(j-1)/2) := by
  classical
  let f := fun i => qexp (α i) (β i) (p i)
  let T := fun j => (List.ofFn f).take j
  let G := fun (b : Fin k → ℝ) (x : ℝ) => ∑ i, b i * f i x
  have hf : ∀ i, ContDiff ℝ ⊤ (f i) := fun i => qexp_contDiff _ _ _
  have H (n : ℕ) (hn : n ≤ k) : boundedZeros (wronskian (T n)) (n*d+n*(n-1)/2) ∧
      ∀ (b : Fin k → ℝ) (r : ℝ), (∀ x > r, wronskian (T n ++ [G b]) x = 0) → ∀ i : Fin k, n ≤ i.val → b i = 0 := by
    induction n with
    | zero =>
      constructor
      · have h0 (x : ℝ) : wronskian [] x = 1 := by
          letI : IsEmpty (Fin ([] : List (ℝ → ℝ)).length) := inferInstanceAs (IsEmpty (Fin 0))
          exact Matrix.det_isEmpty
        have he : zeros (wronskian (T 0)) = ∅ := by ext; simp [zeros,T,h0]
        simp [boundedZeros,he]
      · intro b r h i _
        simp only [T, List.take_zero, List.nil_append, wrOne] at h
        exact qexp_independent_tail α β p hk (fun i => (hd i).1) b r h i
    | succ n ih =>
      obtain ⟨ha, hprev⟩ := ih (by omega)
      let a : Fin k := ⟨n,hn⟩
      have ht : T (n+1) = T n ++ [f a] := wrTake f hn
      obtain ⟨P,hP,hfac⟩ := wronskian_qexp_factor α β p (fun i => (hd i).2) hn
      change wronskian (T (n+1)) = _ at hfac
      have hne : P ≠ 0 := by
        intro he
        let b := fun i : Fin k => if i = a then (1:ℝ) else 0
        have hb : G b = f a := by funext x; simp [G,b,ite_mul]
        have hc := hprev b 0 (by intro x _; rw [hb, ← ht, hfac, he]; simp [qexp]) a le_rfl
        simp [b] at hc
      have hW : boundedZeros (wronskian (T (n+1))) ((n+1)*d+(n+1)*(n+1-1)/2) := by
        have he : zeros (wronskian (T (n+1))) = ↑P.roots.toFinset := by
          ext x
          simp [zeros,hfac,qexp,Real.exp_ne_zero,Polynomial.mem_roots hne,Polynomial.IsRoot.def]
        unfold boundedZeros
        rw [he, Set.ncard_coe_finset]
        exact ⟨Finset.finite_toSet _, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP)⟩
      refine ⟨hW, ?_⟩
      intro b r h i hi
      rw [ht, List.append_assoc, List.singleton_append] at h
      rw [ht] at hW
      let W := wronskian (T n ++ [f a])
      let U := wronskian (T n ++ [G b])
      obtain ⟨s,hs⟩ := hW.1.bddAbove
      have hw : ∀ x ∈ Ioi (max r s), W x ≠ 0 := fun x hx he => (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hx)) (hs (show x ∈ zeros W from he))
      have hg : ContDiff ℝ ⊤ (G b) := ContDiff.sum fun i _ => contDiff_const.mul (hf i)
      have hT := wrSmooth f hf n
      have du := wrDiff _ hT hg
      have dw := wrDiff _ hT (hf a)
      have hz : EqOn (deriv (U / W)) 0 (Ioi (max r s)) := by
        intro x hx
        have hid := wronskian_rolle_identity (T n) (f a) (G b) hT (hf a) hg x (ha.1.countable.dense_compl ℝ x)
        rw [h x (lt_of_le_of_lt (le_max_left _ _) hx),mul_zero] at hid
        rw [deriv_div (du x) (dw x) (hw x hx), mul_comm (deriv U x), mul_comm (U x), hid,zero_div]; rfl
      obtain ⟨c,hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi (du.differentiableOn.div dw.differentiableOn hw) hz
      let b' := fun j => b j - if j = a then c else 0
      have he (x : ℝ) (hx : max r s < x) : wronskian (T n ++ [G b']) x = 0 := by
        have hh := (div_eq_iff (hw x hx)).mp (hc x hx)
        unfold G at *
        rw [wrLin _ _ hf]
        simp only [b',sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,← wrLin (T n) f hf b x]
        exact sub_eq_zero.mpr hh
      have hia : i ≠ a := by intro e; subst i; change n+1 ≤ n at hi; omega
      simpa [b',hia] using hprev b' (max r s) he i (by omega)
  exact (H j hj).1
end Sentinel
