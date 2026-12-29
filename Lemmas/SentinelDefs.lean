module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

open Set
open scoped BigOperators
noncomputable section
namespace Sentinel
def background {n : ℕ} (c μ t : Fin n → ℝ) (x : ℝ) : ℝ := ∑ i : Fin n, c i * Real.exp (-((x - μ i)^2) / (2 * t i))
def exposure (B : ℝ → ℝ) (a w x : ℝ) : ℝ := B x + (a / Real.sqrt w) * Real.exp (-(x^2) / (2 * w) - w / 8)
def flips (L R : ℝ) (f : ℝ → ℝ) : Set ℝ := {x | x ∈ Ioo L R ∧ f x = 0 ∧ ∃ ε > 0, ∀ y z : ℝ, x - ε < y → y < x → x < z → z < x + ε → f y * f z < 0}
def flipCount (B : ℝ → ℝ) (a L R w : ℝ) : ℕ := (flips L R (exposure B a w)).ncard
def interiorEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ := {w | 0 < w ∧ ∃ x ∈ Ioo L R, exposure B a w x = 0 ∧ deriv (exposure B a w) x = 0}
def boundaryEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ := {w | 0 < w ∧ (exposure B a w L = 0 ∨ exposure B a w R = 0)}
def events (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ := interiorEvents B a L R ∪ boundaryEvents B a L R
def candidateVariance (B : ℝ → ℝ) (x : ℝ) : ℝ := -x * B x / deriv B x
def residual (B : ℝ → ℝ) (a x w : ℝ) : ℝ := Real.log (|B x| / |a|) + Real.log w / 2 + x^2 / (2 * w) + w / 8
def centeredEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ := {w | 0 < w ∧ (0 : ℝ) ∈ Ioo L R ∧ deriv B 0 = 0 ∧ exposure B a w 0 = 0}
def offCenterEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ := {w | 0 < w ∧ ∃ x ∈ Ioo L R, x ≠ 0 ∧ B x * a < 0 ∧ deriv B x ≠ 0 ∧ w = candidateVariance B x ∧ residual B a x w = 0}
def zeroBudget (m d : ℕ) : ℕ := m + d*m*(m+1) + ((m-1)*m*(m+1))/3
def eventBudget (n : ℕ) : ℕ := 7 + zeroBudget n 0 + zeroBudget n 1 + 2 * zeroBudget (n*(n+1)/2) 3
def zeros (f : ℝ → ℝ) : Set ℝ := {x | f x = 0}
def boundedZeros (f : ℝ → ℝ) (k : ℕ) : Prop := (zeros f).Finite ∧ (zeros f).ncard ≤ k
def qexp (α β : ℝ) (p : Polynomial ℝ) (x : ℝ) : ℝ := p.eval x * Real.exp (α*x^2+β*x)
def keyLT (α β α' β' : ℝ) : Prop := α < α' ∨ (α = α' ∧ β < β')
def gauss (a w x : ℝ) : ℝ := (a / Real.sqrt w) * Real.exp (-(x^2)/(2*w)-w/8)
def offN (B : ℝ → ℝ) (x : ℝ) : ℝ := x * B x * deriv (deriv B) x - x * (deriv B x)^2 - B x * deriv B x
def offM (B : ℝ → ℝ) (x : ℝ) : ℝ := x * (B x ^ 2 - 4 * (deriv B x)^2) - 4 * B x * deriv B x
def oneLevel (K μ t w : ℝ) : ℝ := K + Real.log w / 2 + w/8 + μ^2/(2*(w-t))
theorem zeroBudget_zero (d : ℕ) : zeroBudget 0 d = 0 := by simp [zeroBudget]
end Sentinel
