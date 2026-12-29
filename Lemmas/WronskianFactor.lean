module

public import Lemmas.GaussianJets
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Sentinel
open Polynomial

def wronskian (fs : List (ℝ → ℝ)) (x : ℝ) : ℝ :=
  (Matrix.of (fun (i j : Fin fs.length) => iteratedDeriv i.val (fs.get j) x)).det

private theorem natDegree_det_row_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (b : Fin n → ℕ) (hA : ∀ i j, (A i j).natDegree ≤ b i) :
    A.det.natDegree ≤ ∑ i, b i := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hprod : (∏ i, A (σ i) i).natDegree ≤ ∑ i, b i := by
    calc
      _ ≤ ∑ i, (A (σ i) i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ i, b (σ i) := Finset.sum_le_sum fun _ _ => hA _ _
      _ = _ := Equiv.sum_comp σ b
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa only [hs, one_smul] using hprod
  · simpa [hs, Units.smul_def] using hprod

theorem wronskian_qexp_factor {k d : ℕ} (α β : Fin k → ℝ) (p : Fin k → Polynomial ℝ) (hd : ∀ i, (p i).natDegree ≤ d) {j : ℕ} (hj : j ≤ k) : ∃ P : Polynomial ℝ, P.natDegree ≤ j*d+j*(j-1)/2 ∧ wronskian ((List.ofFn (fun i => qexp (α i) (β i) (p i))).take j) = qexp (∑ i : Fin j, α (Fin.castLE hj i)) (∑ i : Fin j, β (Fin.castLE hj i)) P := by
  classical
  let a : Fin j → ℝ := fun t => α (Fin.castLE hj t)
  let b : Fin j → ℝ := fun t => β (Fin.castLE hj t)
  let ps : Fin j → Polynomial ℝ := fun t => p (Fin.castLE hj t)
  let fs := (List.ofFn (fun i => qexp (α i) (β i) (p i))).take j
  have hlen : fs.length = j := by simp [fs, List.length_take, Nat.min_eq_left hj]
  let e : Fin j ≃ Fin fs.length := finCongr hlen.symm
  have hget (t : Fin j) : fs.get (e t) = qexp (a t) (b t) (ps t) := by
    simp only [fs, List.get_eq_getElem, List.getElem_take, List.getElem_ofFn]
    rfl
  have hjet (i t : Fin j) : ∃ q : Polynomial ℝ, q.natDegree ≤ d + i.val ∧
      iteratedDeriv i.val (qexp (a t) (b t) (ps t)) = qexp (a t) (b t) q := by
    obtain ⟨q, hq, heq⟩ := qexp_jet (a t) (b t) (ps t) i.val
    exact ⟨q, hq.trans (Nat.add_le_add_right (hd _) _), heq⟩
  choose Q hQ hQeq using hjet
  let A : Matrix (Fin j) (Fin j) (Polynomial ℝ) := Matrix.of Q
  refine ⟨A.det, ?_, ?_⟩
  · calc
      _ ≤ ∑ i : Fin j, (d + i.val) := natDegree_det_row_bound A _ hQ
      _ = j*d+j*(j-1)/2 := by
        have hi : (∑ i : Fin j, i.val) = j * (j - 1) / 2 := by
          simpa only [id_eq] using
            (Fin.sum_univ_eq_sum_range (fun x : ℕ => x) j).trans (Finset.sum_range_id j)
        rw [Finset.sum_add_distrib, hi]
        simp
  · funext x
    let ex : Fin j → ℝ := fun i => Real.exp (a i * x^2 + b i * x)
    let B : Matrix (Fin j) (Fin j) ℝ := (Polynomial.evalRingHom x).mapMatrix A
    let J : Matrix (Fin fs.length) (Fin fs.length) ℝ :=
      Matrix.of (fun i t => iteratedDeriv i.val (fs.get t) x)
    have hmat : J.submatrix e e = B * Matrix.diagonal ex := by
      ext i t
      rw [Matrix.submatrix_apply, Matrix.mul_diagonal]
      change iteratedDeriv i.val (fs.get (e t)) x = (A i t).eval x * ex t
      rw [hget, hQeq]
      rfl
    have hex : (∏ i, ex i) = Real.exp ((∑ i, a i) * x^2 + (∑ i, b i) * x) := by
      rw [← Real.exp_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    change J.det = A.det.eval x * Real.exp ((∑ i, a i) * x^2 + (∑ i, b i) * x)
    rw [← Matrix.det_submatrix_equiv_self e J, hmat, Matrix.det_mul, Matrix.det_diagonal, hex]
    change B.det * _ = (Polynomial.evalRingHom x) A.det * _
    rw [RingHom.map_det]
end Sentinel
