module

public import Lemmas.ZeroBudget
public import Lemmas.PairBudget
public import Lemmas.DominantSlopeTerm
public import Lemmas.OffCenterGaps

@[expose] public section

open Set Sentinel
private theorem zbound {n d : ℕ} {B : ℝ → ℝ} {α β : Fin n → ℝ} {p : Fin n → Polynomial ℝ} (h : ∀ x, B x = ∑ i, qexp (α i) (β i) (p i) x) (hd : ∀ i, (p i).natDegree ≤ d) (hb : B ≠ 0) : boundedZeros B (zeroBudget n d) := by
  rw [funext h] at hb ⊢
  exact qexp_zero_budget α β p hd hb
private theorem zunion {X Y : Set ℝ} {a b : ℕ} (h : X.Finite ∧ X.ncard ≤ a) (g : Y.Finite ∧ Y.ncard ≤ b) : (X ∪ Y).Finite ∧ (X ∪ Y).ncard ≤ a+b :=
  ⟨h.1.union g.1,(ncard_union_le _ _).trans (Nat.add_le_add h.2 g.2)⟩
theorem Sentinel.offcenter_bound {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ) (ht : ∀ i, 0 < t i) : (let S := offCenterEvents (background c μ t) a L R; S.Finite ∧ S.ncard ≤ 2 + zeroBudget n 0 + zeroBudget n 1 + 2 * zeroBudget (n*(n+1)/2) 3) := by
  classical
  let B := background c μ t
  let X := {x ∈ Ioo L R | x ≠ 0 ∧ B x*a < 0 ∧ deriv B x ≠ 0 ∧ 0 < candidateVariance B x ∧ residual B a x (candidateVariance B x) = 0}
  have he : offCenterEvents B a L R = candidateVariance B '' X := by
    ext w
    constructor
    · rintro ⟨hw,x,hx,h0,ha,hp,rfl,hr⟩
      exact ⟨x,⟨hx,h0,ha,hp,hw,hr⟩,rfl⟩
    · rintro ⟨x,⟨hx,h0,ha,hp,hw,hr⟩,rfl⟩
      exact ⟨hw,x,hx,h0,ha,hp,rfl,hr⟩
  dsimp only
  rw [he]
  rcases X.eq_empty_or_nonempty with h|⟨x,hx,hx0,hax,hpx,_⟩
  · simp [h]
  have hb : B ≠ 0 := fun e => left_ne_zero_of_mul hax.ne (congrFun e x)
  have hp : deriv B ≠ 0 := fun e => hpx (congrFun e x)
  obtain ⟨hs,⟨α,β,p,hd,heB⟩,⟨α',β',p',hd',heP⟩⟩ := background_expansions c μ t ht
  obtain ⟨A,C,P,Q,hD,hN,hM⟩ := pair_expansions c μ t ht
  have hzB := zbound heB (d := 0) (fun i => (hd i).2) hb
  have hzP := zbound heP hd' hp
  have hzM := zbound hM (d := 3) (fun i => (hD i).2) (offM_ne_zero c μ t ht hb)
  let N := {x | offN B ≠ 0 ∧ offN B x = 0}
  have hzN : N.Finite ∧ N.ncard ≤ zeroBudget (n*(n+1)/2) 3 := by
    by_cases h : offN B = 0
    · simp [N,h]
    · have e : N = zeros (offN B) := by ext; simp [N,h,zeros]
      rw [e]
      exact zbound hN (fun i => (hD i).1) h
  have h0 : ({0} : Set ℝ).Finite ∧ ({0} : Set ℝ).ncard ≤ 1 := by simp
  have hH := zunion h0 (zunion hzB (zunion hzP (zunion hzN hzM)))
  have hdiff : Differentiable ℝ (deriv B) := (ContDiff.deriv' (n := ⊤) (hs.of_le le_top)).differentiable (by simp)
  have hh := ordered_image_bound X _ (candidateVariance B) _ hH.1 hH.2 (by
    intro u hu v hv huv hne
    obtain ⟨z,hz,hz'⟩ := offcenter_gap B a (hs.differentiable (by simp)) hdiff huv hu.2 hv.2 hne
    exact ⟨z,hz,hz'⟩)
  refine ⟨hh.1,hh.2.trans ?_⟩
  omega
