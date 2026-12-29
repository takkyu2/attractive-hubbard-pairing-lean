module

public import Pairing.TripCost
public import Pairing.JumpProb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Microscopic choices of jump windows and their exact normalizations -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

structure Dial (n : ℕ) (X J : Type) where
  T : Record X (side n)
  e : J ↪ X
  R : Tape n J
  t : ℝ
  β : ℝ
  h : ℕ

variable {n : ℕ} {b : Bin n} {j l : J} (a : Dial n X J)
local notation "Ω" => liveMass a.T b a.R j l a.t a.β a.h
local notation "χ" => choices b a.R j l a.h
local notation "λ₁" => liveAmplitude a.T b a.R j l a.t a.β
local notation "κ" => chooseTime a.T b a.R j l a.t a.β a.h

omit [Fintype X] [AddCommGroup X]

theorem Dial.exact (ha : Ω ≠ 0) : ∑ i, κ i = 1 := by
  simp only [chooseTime,← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ χ then λ₁ i ^ 2 else 0),← sum_filter]
  have he : (range b.len).filter (· ∈ χ) = χ := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => (mem_filter.mp hi).1)
  rw [he,show (∑ i ∈ χ, λ₁ i ^ 2) = Ω from rfl,div_self ha]

theorem Dial.support {i : Fin b.len} (hi : κ i ≠ 0) :
    i.val ∈ χ ∧ λ₁ i.val ≠ 0 ∧ Ω ≠ 0 := by
  refine ⟨Classical.byContradiction fun hn => hi ?_,fun hn => hi ?_,fun hn => hi ?_⟩ <;>
    simp [chooseTime,hn]

theorem drift {r v : ℝ} (hη : 0 < η) (he : 12*η ≤ 1)
    (h : |r-v| < 6*η*v) :
    0 < v ∧ 0 < r ∧ |Real.log (r/v)| ≤ 12*η := by
  have hv : 0 < v := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h) (by positivity)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have hl : v ≤ 2*r := by linarith only [h₁,mul_le_mul_of_nonneg_right he hv.le]
  have hr : 0 < r := by linarith only [hv,hl]
  have hm := Real.log_le_sub_one_of_pos (div_pos hv hr)
  rw [← inv_div,Real.log_inv,inv_div] at hm
  refine ⟨hv,hr,abs_le.mpr ⟨?_,?_⟩⟩
  · have hb : v/r ≤ 1+12*η := (div_le_iff₀ hr).mpr (by
      linarith only [h₁,mul_le_mul_of_nonneg_left hl hη.le])
    linarith only [hm,hb]
  have hb : r/v ≤ 1+6*η := (div_le_iff₀ hv).mpr (by linarith only [h₂])
  linarith only [Real.log_le_sub_one_of_pos (div_pos hr hv),hb,hη]

end Passage
end AH.Census.Group.Heat.Motion
