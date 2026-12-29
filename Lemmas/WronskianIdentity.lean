module

public import Lemmas.WronskianFactor
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Instances.Matrix

@[expose] public section


noncomputable section
namespace Sentinel
open Matrix

private theorem jetCD {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ContDiff.deriv' (ih.of_le le_top)

theorem contDiff_wronskian (fs : List (ℝ → ℝ)) (hs : ∀ h ∈ fs, ContDiff ℝ ⊤ h) :
    ContDiff ℝ ⊤ (wronskian fs) := by
  unfold wronskian
  simp only [det_apply', of_apply]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact jetCD (hs _ (fs.get_mem i)) _

private def detMap (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := by
    change Continuous (fun m : ι → ι → ℝ => (Matrix.of m).det)
    apply Continuous.matrix_det
    exact continuous_id

private theorem deriveRows {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ℝ → ι → ι → ℝ) (M' : ι → ι → ℝ) (x : ℝ)
    (h : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) x) :
    deriv (fun t => (Matrix.of (M t)).det) x = ∑ i, (Matrix.of (Function.update (M x) i (M' i))).det := by
  have hm : HasDerivAt M M' x := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  have hd := (((detMap ι).hasFDerivAt (M x)).comp_hasDerivAt x hm).deriv
  rw [ContinuousMultilinearMap.linearDeriv_apply] at hd
  exact hd

private def jets {ι : Type} (r : ι → ℕ) (fs : List (ℝ → ℝ)) (x : ℝ) : Matrix ι (Fin fs.length) ℝ :=
  of fun i j => iteratedDeriv (r i) (fs.get j) x

private def border (fs ts : List (ℝ → ℝ)) (r : Fin ts.length → ℕ) (x : ℝ) :=
  fromBlocks (jets (Fin.val (n := fs.length)) fs x) (jets (Fin.val (n := fs.length)) ts x)
    (jets r fs x) (jets r ts x)

private theorem splitW (fs ts : List (ℝ → ℝ)) (x : ℝ) :
    wronskian (fs ++ ts) x = (border fs ts (fun i => fs.length + i.val) x).det := by
  let e : Fin fs.length ⊕ Fin ts.length ≃ Fin (fs ++ ts).length :=
    finSumFinEquiv.trans (finCongr (List.length_append.symm))
  have hl (j : Fin fs.length) : (fs ++ ts).get (e (.inl j)) = fs.get j := by
    simp only [List.get_eq_getElem]
    exact List.getElem_append_left j.isLt
  have hr (j : Fin ts.length) : (fs ++ ts).get (e (.inr j)) = ts.get j := by
    simp only [List.get_eq_getElem, e, Equiv.trans_apply, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  unfold wronskian
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext i j
  cases i <;> cases j <;> simp only [submatrix_apply, of_apply, hl, hr] <;> rfl

private theorem singleW (fs : List (ℝ → ℝ)) (f : ℝ → ℝ) (x : ℝ) :
    wronskian (fs ++ [f]) x = (border fs [f] (fun _ => fs.length) x).det := by
  rw [splitW]
  have he : (fun i : Fin [f].length => fs.length + i.val) = (fun _ => fs.length) := by
    funext i
    rw [@Subsingleton.elim (Fin 1) _ i 0]
    rfl
  rw [he]

-- Differentiating any prefix row duplicates the following row.
private theorem deriveW (fs : List (ℝ → ℝ)) (f : ℝ → ℝ)
    (hs : ∀ h ∈ fs, ContDiff ℝ ⊤ h) (hf : ContDiff ℝ ⊤ f) (x : ℝ) :
    deriv (wronskian (fs ++ [f])) x = (border fs [f] (fun _ => fs.length + 1) x).det := by
  let r : Fin fs.length ⊕ Fin 1 → ℕ := Sum.elim Fin.val (fun _ => fs.length)
  let F : Fin fs.length ⊕ Fin 1 → ℝ → ℝ := Sum.elim fs.get (fun _ => f)
  let M := fun (y : ℝ) i j => iteratedDeriv (r i) (F j) y
  let N := fun i j => iteratedDeriv (r i + 1) (F j) x
  have hF : ∀ j, ContDiff ℝ ⊤ (F j) := by
    rintro (j | j)
    · exact hs _ (fs.get_mem j)
    · exact hf
  have he : wronskian (fs ++ [f]) = fun t => (of (M t)).det := by
    funext t
    rw [singleW]
    congr 1
    ext i j
    cases i <;> cases j <;> try rfl
    all_goals rename_i j; rw [@Subsingleton.elim (Fin 1) _ j 0]; rfl
  have hd : ∀ i j, HasDerivAt (fun t => M t i j) (N i j) x := by
    intro i j
    dsimp only [M, N]
    rw [iteratedDeriv_succ]
    exact ((jetCD (hF j) (r i)).differentiable (by simp) x).hasDerivAt
  rw [he, deriveRows M N x hd, Finset.sum_eq_single_of_mem (Sum.inr (0 : Fin 1)) (Finset.mem_univ _)]
  · congr 1
    ext i j
    cases i with
    | inl i =>
      rw [of_apply, Function.update_of_ne (by simp)]
      cases j with
      | inl j => rfl
      | inr j => rw [Subsingleton.elim j (0 : Fin 1)]; rfl
    | inr i =>
      rw [Subsingleton.elim i (0 : Fin 1), of_apply, Function.update_self]
      cases j with
      | inl j => rfl
      | inr j => rw [Subsingleton.elim j (0 : Fin 1)]; rfl
  · intro i _ hi
    have hn : ∃ k, r k = r i + 1 := by
      cases i with
      | inr i => exact (hi (congrArg Sum.inr (Subsingleton.elim i 0))).elim
      | inl i =>
        by_cases h : i.val + 1 < fs.length
        · exact ⟨Sum.inl ⟨_, h⟩, rfl⟩
        · refine ⟨Sum.inr 0, ?_⟩
          change fs.length = i.val + 1
          omega
    obtain ⟨k, hk⟩ := hn
    have hki : k ≠ i := by rintro rfl; omega
    apply det_zero_of_row_eq hki.symm
    change Function.update (M x) i (N i) i = Function.update (M x) i (N i) k
    rw [Function.update_self, Function.update_of_ne hki]
    funext j
    dsimp only [M, N]
    rw [hk]

-- Each scalar border is one entry of the two-row Schur complement.
private def residualJet (fs : List (ℝ → ℝ)) (x : ℝ) (T : Matrix (Fin fs.length) (Fin fs.length) ℝ)
    (n : ℕ) (f : ℝ → ℝ) :=
  iteratedDeriv n f x - ∑ j, (∑ k, iteratedDeriv n (fs.get k) x * T k j) * iteratedDeriv j.val f x

private theorem schurW (fs : List (ℝ → ℝ)) (f g : ℝ → ℝ) (x : ℝ) (h : wronskian fs x ≠ 0) :
    (border fs [f] (fun _ => fs.length) x).det * (border fs [g] (fun _ => fs.length + 1) x).det -
    (border fs [f] (fun _ => fs.length + 1) x).det * (border fs [g] (fun _ => fs.length) x).det =
    wronskian fs x * (border fs [f,g] (fun i => fs.length + i.val) x).det := by
  let A := jets (Fin.val (n := fs.length)) fs x
  let _ : Invertible A := ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)).invertible
  let R := residualJet fs x (⅟A)
  have one (u : ℝ → ℝ) (n : ℕ) : (border fs [u] (fun _ => n) x).det = wronskian fs x * R n u := by
    unfold border
    rw [det_fromBlocks₁₁, det_unique (n := Fin 1)]
    rfl
  have two : (border fs [f,g] (fun i => fs.length + i.val) x).det = wronskian fs x *
      (R fs.length f * R (fs.length + 1) g - R fs.length g * R (fs.length + 1) f) := by
    unfold border
    rw [det_fromBlocks₁₁, det_fin_two]
    rfl
  rw [one, one, one, one, two]
  ring

theorem wronskian_rolle_identity (fs : List (ℝ → ℝ)) (f g : ℝ → ℝ)
    (hs : ∀ h ∈ fs, ContDiff ℝ ⊤ h) (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (x : ℝ) (hx : x ∈ closure {y | wronskian fs y ≠ 0}) :
    wronskian (fs ++ [f]) x * deriv (wronskian (fs ++ [g])) x -
    deriv (wronskian (fs ++ [f])) x * wronskian (fs ++ [g]) x =
    wronskian fs x * wronskian (fs ++ [f,g]) x := by
  have happ (ts : List (ℝ → ℝ)) (ht : ∀ h ∈ ts, ContDiff ℝ ⊤ h) :
      ContDiff ℝ ⊤ (wronskian (fs ++ ts)) :=
    contDiff_wronskian _ fun u hu => (List.mem_append.mp hu).elim (hs u) (ht u)
  have cf := happ [f] (by simpa using hf)
  have cg := happ [g] (by simpa using hg)
  have cfg := happ [f,g] (by simp [hf, hg])
  have hEq : Set.EqOn (fun y => wronskian (fs ++ [f]) y * deriv (wronskian (fs ++ [g])) y -
      deriv (wronskian (fs ++ [f])) y * wronskian (fs ++ [g]) y)
      (fun y => wronskian fs y * wronskian (fs ++ [f,g]) y) {y | wronskian fs y ≠ 0} := by
    intro y hy
    dsimp only
    rw [deriveW fs f hs hf, deriveW fs g hs hg, singleW fs f, singleW fs g, splitW fs [f,g]]
    exact schurW fs f g y hy
  exact hEq.closure ((cf.continuous.mul (ContDiff.deriv' (n := ⊤) (cg.of_le le_top)).continuous).sub
    ((ContDiff.deriv' (n := ⊤) (cf.of_le le_top)).continuous.mul cg.continuous))
    ((contDiff_wronskian fs hs).continuous.mul cfg.continuous) hx

end Sentinel
