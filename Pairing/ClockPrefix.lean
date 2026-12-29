module

public import Pairing.StreamUnique
public import Pairing.PulseSelectTable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Telescoping site indicators over an injectively timed word -/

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

omit [Fintype I] [Fintype X] in
theorem telescope (hd : Function.Injective d) (δ : I → X) (x : X) (w : Word B I)
    (ψ : X → ℝ) (k : ℕ) :
    ∑ b ∈ before d k, (ψ (x + walked δ (before d (d b)) w + direction δ (w b)) -
        ψ (x + walked δ (before d (d b)) w)) =
      ψ (x + walked δ (before d k) w) - ψ x := by
  induction k with
  | zero => simp [before,walked]
  | succ k ih =>
    by_cases he : ∃ b, d b = k
    · obtain ⟨b,rfl⟩ := he
      have hb : before d (d b+1) = insert b (before d (d b)) := by
        ext a
        simp [before,le_iff_eq_or_lt,hd.eq_iff]
      have ha : b ∉ before d (d b) := by simp [before]
      rw [hb,sum_insert ha,ih]
      rw [walked,walked,sum_insert ha,add_comm (direction δ (w b)),← add_assoc]
      ring
    have hb : before d (k+1) = before d k := by
      ext b
      have h : d b ≠ k := fun hh => he ⟨b,hh⟩
      simp only [before,mem_filter,mem_univ,true_and]
      omega
    rwa [hb]

def orderAt (A : B → Bin n) (w : Word B I) (z : Slots A w) (b : B) :=
  ((A b).stage (if hb : w b ≠ none then (z ⟨b,hb⟩).val else 0)).val

def location (A : B → Bin n) (δ : I → X) (x : X) (w : Word B I)
    (z : Slots A w) (u : Fin (side n)) :=
  x + walked δ (before (orderAt A w z) u.val) w

local notation "d₀" => orderAt A w z

omit [Fintype B] [Fintype I] in
theorem move_time (l : Steps w) : d₀ l.val = ((A l.val).stage (z l)).val := by
  simp [orderAt,l.property]

end Passage
end AH.Census.Group.Heat.Motion
