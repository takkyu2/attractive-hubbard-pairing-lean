module

public import Pairing.ClockPrefix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordinary steps and the stationary bins have a common strict order -/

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

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

open Pulse
variable {T T' : Record X (side n)} {V V' : Finset (Block X I n)}
    {t U μ β : ℝ} {h : ℕ} {S S' : Finset (Coord n)}
    {j : J ↪ X} {j' : J' ↪ X}
    {g : Steps w → Block X I n} {z : Slots A w}
    {G : Type} {F : J → G} {c₀ : G}

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "B₀" => beforeBin A δ x w

variable (r : Ribbon S A L)
include r

omit [Fintype I] in
theorem marked_time (b : B) (z : Slots A w) : ∃ i : Fin (A b).len,
    (orderAt A w z) b = ((A b).stage i).val := by
  by_cases hb : w b ≠ none
  · exact ⟨z ⟨b,hb⟩,move_time (z := z) ⟨b,hb⟩⟩
  have hl : 0 < (A b).len := by have := r.long b; have := r.pos; omega
  exact ⟨⟨0,hl⟩,by rw [orderAt,dite_eq_right hb]⟩

omit [Fintype I] in
theorem order_iff (z : Slots A w) (b b' : B) :
    (orderAt A w z) b < (orderAt A w z) b' ↔ (A b).first < (A b').first := by
  by_cases h : b = b'
  · simp [h]
  obtain ⟨i,hi⟩ := marked_time r b z
  obtain ⟨j,hj⟩ := marked_time r b' z
  rw [hi,hj]
  exact r.moments (u := i) (v := j) h

omit [Fintype I] in
theorem order_inj (z : Slots A w) : Function.Injective (orderAt A w z) := by
  intro b b' he
  obtain ⟨i,hi⟩ := marked_time r b z
  obtain ⟨j,hj⟩ := marked_time r b' z
  have hs : (A b).stage i = (A b').stage j := Fin.ext (hi.symm.trans (he.trans hj))
  have ha : Wire.zIndex n ((A b).stage i) ∈ (A b).indices := by
    simpa [Bin.stage] using (A b).slot_mem i.isLt
  have hb : Wire.zIndex n ((A b').stage j) ∈ (A b').indices := by
    simpa [Bin.stage] using (A b').slot_mem j.isLt
  rw [hs] at ha
  exact of_not_not fun h => disjoint_left.mp (r.fill.1.dis _ _ h) ha hb

omit [Fintype I] [Fintype X] in
theorem walked_before (z : Slots A w) (b : B) :
    x + walked δ (before (orderAt A w z) ((orderAt A w z) b)) w = B₀ b := by
  simp only [walked,before,sum_filter,order_iff r z,beforeBin]

omit [Fintype I] [Fintype X] in
theorem changes (z : Slots A w) (ψ : X → ℝ) (u : Fin (side n)) :
    ∑ b ∈ before (orderAt A w z) u.val, (ψ (B₀ b + direction δ (w b)) - ψ (B₀ b)) =
      ψ ((location A δ x w z) u) - ψ x := by
  simpa only [walked_before r z,location] using telescope (order_inj r z) δ x w ψ u.val

end Passage
end AH.Census.Group.Heat.Motion
