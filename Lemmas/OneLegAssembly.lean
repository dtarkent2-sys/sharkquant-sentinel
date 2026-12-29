module

public import Lemmas.OneLegLevels
public import Lemmas.OneLegBound
public import Lemmas.SharpWitness

@[expose] public section

open Set

theorem Sentinel.oneleg_assembly : (∀ (c μ t : Fin 1 → ℝ) (a L R : ℝ), (∀ i, 0 < t i) → a ≠ 0 → L < R → (Sentinel.interiorEvents (Sentinel.background c μ t) a L R).Finite ∧ (Sentinel.interiorEvents (Sentinel.background c μ t) a L R).ncard ≤ 2) ∧ (∃ (c μ t : Fin 1 → ℝ) (a L R : ℝ), (∀ i, 0 < t i) ∧ a ≠ 0 ∧ L < R ∧ (Sentinel.interiorEvents (Sentinel.background c μ t) a L R).ncard = 2) := by
  have hub : ∀ (c μ t : Fin 1 → ℝ) (a L R : ℝ), (∀ i, 0 < t i) → a ≠ 0 →
      (Sentinel.interiorEvents (Sentinel.background c μ t) a L R).Finite ∧
      (Sentinel.interiorEvents (Sentinel.background c μ t) a L R).ncard ≤ 2 := by
    intro c μ t a L R ht ha
    have hone (f : Fin 1 → ℝ) : f = fun _ => f 0 := by
      funext i
      rw [Fin.eq_zero i]
    rw [hone c, hone μ, hone t]
    let S : Set ℝ := {w | 0 < w ∧ (μ 0 = 0 ∨ w ≠ t 0) ∧
      Sentinel.oneLevel (Real.log (|c 0/a|)) (μ 0) (t 0) w = 0}
    have hs : Sentinel.interiorEvents (Sentinel.background (fun _ : Fin 1 => c 0)
        (fun _ => μ 0) (fun _ => t 0)) a L R ⊆ S := by
      intro w hw
      obtain ⟨hw₀, _, hw', heq⟩ := (Sentinel.oneleg_level_equivalence
        (c 0) (μ 0) (t 0) a L R (ht 0) ha).1 w hw
      exact ⟨hw₀, hw', heq⟩
    obtain ⟨hf, hn⟩ := Sentinel.onelevel_two (Real.log (|c 0/a|)) (μ 0) (t 0) (ht 0)
    exact ⟨hf.subset hs, (Set.ncard_le_ncard hs hf).trans hn⟩
  refine ⟨fun c μ t a L R ht ha _ => hub c μ t a L R ht ha, ?_⟩
  let a : ℝ := Real.exp 2
  have ha : 0 < a := Real.exp_pos _
  have hK : Real.log (|(-1 : ℝ)/a|) = -2 := by
    dsimp [a]
    rw [abs_div, abs_neg, abs_one, abs_of_pos (Real.exp_pos _), one_div,
      ← Real.exp_neg, Real.log_exp]
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hc : (-1 : ℝ)*a < 0 := mul_neg_of_neg_of_pos (by norm_num) ha
  let c : Fin 1 → ℝ := fun _ => -1
  let μ : Fin 1 → ℝ := fun _ => 1
  let t : Fin 1 → ℝ := fun _ => 1
  let E := Sentinel.interiorEvents (Sentinel.background c μ t) a 0 5
  have mem (w : ℝ) (hw : 5/4 < w) (hz : Sentinel.oneLevel (-2) 1 1 w = 0) : w ∈ E := by
    have hden : 0 < w-1 := by linarith
    have hx : (1 : ℝ)*w/(w-1) ∈ Set.Ioo 0 5 := by
      exact ⟨div_pos (by linarith) hden, (div_lt_iff₀ hden).2 (by linarith)⟩
    exact (Sentinel.oneleg_level_equivalence (-1) 1 1 a 0 5 h1 ha.ne').2 w
      (by linarith) (by linarith) hc hx (hK ▸ hz)
  obtain ⟨u, v, hu, hu₂, hv₂, _, hu0, hv0⟩ := Sentinel.oneleg_two_witness
  have huv : u ≠ v := (hu₂.trans hv₂).ne
  have hpair : ({u,v} : Set ℝ) ⊆ E := by
    intro x hx
    rcases (Set.mem_insert_iff.mp hx) with hxu | hx
    · exact hxu.symm ▸ mem u hu hu0
    · have h : x = v := Set.mem_singleton_iff.mp hx
      exact h.symm ▸ mem v (by linarith) hv0
  obtain ⟨hf, hn⟩ := hub c μ t a 0 5 (fun _ => h1) ha.ne'
  have hlow : 2 ≤ E.ncard := by simpa only [Set.ncard_pair huv] using Set.ncard_le_ncard hpair hf
  exact ⟨c, μ, t, a, 0, 5, fun _ => h1, ha.ne', by norm_num, le_antisymm hn hlow⟩
