module

public import Pairing.ClockRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The position at a fine pin in a bin is its pre-step or post-step site -/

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
theorem rank_bounds (b : B) (z : Slots A w) :
    (A b).first ≤ orderAt A w z b ∧ orderAt A w z b < (A b).stop := by
  obtain ⟨i,hi⟩ := marked_time r b z
  rw [hi]
  exact r.where_in i.isLt

omit [Fintype I] in
theorem rank_side (z : Slots A w) (hu : (A b).first ≤ u₀.val) (hv : u₀.val < (A b).stop)
    (hn : b' ≠ b) :
    orderAt A w z b' < u₀.val ↔ orderAt A w z b' < orderAt A w z b := by
  obtain ⟨i,hi⟩ := marked_time r b z
  obtain ⟨j,hj⟩ := marked_time r b' z
  have hv₁ := r.where_in (i := b) i.isLt
  have hv₂ := r.where_in (i := b') j.isLt
  have he : orderAt A w z b' ≠ orderAt A w z b := (order_inj r z).ne hn
  rcases lt_or_gt_of_ne he with h|h
  · have hh := r.separate hn j.isLt i.isLt (by rw [hi,hj] at h; exact h)
    omega
  have hh := r.separate hn.symm i.isLt j.isLt (by rw [hi,hj] at h; exact h)
  omega

omit [Fintype I] [Fintype X] in
theorem spot (z : Slots A w) (hu : (A b).first ≤ u₀.val) (hv : u₀.val < (A b).stop) :
    location A δ x w z u₀ = if orderAt A w z b < u₀.val then
      B₀ b + direction δ (w b) else B₀ b := by
  rw [location,← walked_before r z b]
  split
  next h =>
    have he : before (orderAt A w z) u₀.val =
        insert b (before (orderAt A w z) (orderAt A w z b)) := by
      ext c
      by_cases hh : c = b
      · subst c; simp [before,h]
      simp [before,hh,rank_side r z hu hv hh]
    rw [he,walked,walked,sum_insert (by simp [before])]
    rw [add_comm (direction δ (w b)),← add_assoc]
  next h =>
    have he : before (orderAt A w z) u₀.val =
        before (orderAt A w z) (orderAt A w z b) := by
      ext c
      by_cases hh : c = b
      · subst c; simp [before,h]
      simp [before,rank_side r z hu hv hh]
    rw [he]

end Passage
end AH.Census.Group.Heat.Motion
