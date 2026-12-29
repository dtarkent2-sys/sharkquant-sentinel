module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section


set_option autoImplicit false
open Set
open scoped BigOperators
noncomputable section

namespace Sentinel

def background {n : ℕ} (c μ t : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, c i * Real.exp (-((x - μ i)^2) / (2 * t i))

-- Arguments after the weight are total variance and centered log spot.
def exposure (B : ℝ → ℝ) (a w x : ℝ) : ℝ :=
  B x + (a / Real.sqrt w) * Real.exp (-(x^2) / (2 * w) - w / 8)

def flips (L R : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {x | x ∈ Ioo L R ∧ f x = 0 ∧
    ∃ ε > 0, ∀ y z : ℝ, x - ε < y → y < x → x < z → z < x + ε → f y * f z < 0}

def flipCount (B : ℝ → ℝ) (a L R w : ℝ) : ℕ :=
  (flips L R (exposure B a w)).ncard

def interiorEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ :=
  {w | 0 < w ∧ ∃ x ∈ Ioo L R, exposure B a w x = 0 ∧ deriv (exposure B a w) x = 0}

def boundaryEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ :=
  {w | 0 < w ∧ (exposure B a w L = 0 ∨ exposure B a w R = 0)}

def events (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ :=
  interiorEvents B a L R ∪ boundaryEvents B a L R

def candidateVariance (B : ℝ → ℝ) (x : ℝ) : ℝ :=
  -x * B x / deriv B x

def residual (B : ℝ → ℝ) (a x w : ℝ) : ℝ :=
  Real.log (|B x| / |a|) + Real.log w / 2 + x^2 / (2 * w) + w / 8

def centeredEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ :=
  {w | 0 < w ∧ (0 : ℝ) ∈ Ioo L R ∧ deriv B 0 = 0 ∧ exposure B a w 0 = 0}

def offCenterEvents (B : ℝ → ℝ) (a L R : ℝ) : Set ℝ :=
  {w | 0 < w ∧ ∃ x ∈ Ioo L R, x ≠ 0 ∧ B x * a < 0 ∧
    deriv B x ≠ 0 ∧ w = candidateVariance B x ∧ residual B a x w = 0}

-- Budget for distinct zeros of a nonzero sum of polynomial-weighted quadratic exponentials.
def zeroBudget (m d : ℕ) : ℕ :=
  m + d * m * (m + 1) + ((m - 1) * m * (m + 1)) / 3

def eventBudget (n : ℕ) : ℕ :=
  7 + zeroBudget n 0 + zeroBudget n 1 + 2 * zeroBudget (n * (n + 1) / 2) 3

end Sentinel

open Sentinel

theorem Sentinel.sentinelBifurcation {n : ℕ} (c μ t : Fin n → ℝ) (a L R : ℝ)
    (ht : ∀ i, 0 < t i) (ha : a ≠ 0) (hLR : L < R) :
    let B := background c μ t
    let E := events B a L R
    interiorEvents B a L R = centeredEvents B a L R ∪ offCenterEvents B a L R ∧
    E.Finite ∧ E.ncard ≤ eventBudget n ∧
    (∀ w : ℝ, 0 < w → (flips L R (exposure B a w)).Finite) ∧
    (∀ u v : ℝ, 0 < u → 0 < v → Disjoint (uIcc u v) E →
      flipCount B a L R u = flipCount B a L R v) ∧
    (∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
      ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Icc lo hi ∧
        S.card ≤ 2 * (E ∩ Icc lo hi).ncard + 1 ∧
        (∀ w ∈ Icc lo hi, ∃ s ∈ S, (s = w ∨ Disjoint (uIcc w s) E) ∧
          flipCount B a L R w = flipCount B a L R s) ∧
        (flipCount B a L R '' Icc lo hi) = (flipCount B a L R '' (↑S : Set ℝ))) := by sorry

theorem Sentinel.oneLegInteriorSharp :
    (∀ (c μ t : Fin 1 → ℝ) (a L R : ℝ), (∀ i, 0 < t i) → a ≠ 0 → L < R →
      (interiorEvents (background c μ t) a L R).Finite ∧
      (interiorEvents (background c μ t) a L R).ncard ≤ 2) ∧
    (∃ (c μ t : Fin 1 → ℝ) (a L R : ℝ), (∀ i, 0 < t i) ∧ a ≠ 0 ∧ L < R ∧
      (interiorEvents (background c μ t) a L R).ncard = 2) := by sorry
