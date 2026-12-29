module

public import Pairing.CorridorGood
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical and coarse spatial data with a shortcut only for the instantaneous source -/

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

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

variable {Ω : Type} {g : Spectral.Grid δ L}

namespace Rules
variable (R : Rules g A A' ι Y J J' Ω)

variable {π : X → Ω} {r₀ : ℕ}
local notation "d₀" => R.dist
local notation "e₀" => R.board.target

structure Map (R : Rules g A A' ι Y J J' Ω) (π : X → Ω) (σ D H : ℝ) (r₀ : ℕ) : Prop where
  x : ∀ i, π (R.x i) = R.board.origin i
  y : ∀ y, π (R.y y) = R.board.target y
  pin : ∀ a, π (R.mid a) = R.board.pin a
  ordinary : Veil.Measure R.board.dist
  improve : ∀ a b, R.dist a b ≤ R.board.dist a b
  pinch : ∀ a, R.dist (R.board.pin a) (R.board.pin (!a)) = 0
  step : ∀ x y, nextTo δ x y → R.dist (π x) (π y) ≤ 1
  enter : ∀ x y, R.board.dist (π x) (π y) ≤ R.board.walk →
    inBox g (D*σ-⌊σ⌋₊) (y-x)
  exit : ∀ x y, inBox g ((D+H)*σ) (y-x) → R.dist (π x) (π y) ≤ r₀
  last : ∀ x y, inBox g (D*σ) (y-x) → R.dist (π x) (π y) ≤ r₀
  reach : 2*r₀ + 1 + 2*r₀ ≤ R.reach

variable {R} (hm : R.Map π σ D H r₀)
omit [Fintype X] [Fintype I] [Fintype B] [Fintype C] [Nonempty J] [Nonempty J']
include hm

theorem Map.fits (hs : R.board.home ≤ R.board.walk) (hp : R.board.permit i l) :
    R.FitsPick σ D i l := by
  have hc (x y : X) (h : R.board.dist (π x) (π y) ≤ R.board.walk) :
      inBox g (D*σ) (y-x) := (hm.enter _ _ h).mono g (sub_le_self _ (Nat.cast_nonneg _))
  unfold FitsPick
  unfold Table.Cells.permit at hp
  cases hh : l.s with
  | none =>
    rw [hh] at hp
    exact hm.enter _ _ (by rw [hm.x,hm.y]; exact hp)
  | some a =>
    rw [hh] at hp
    change R.board.reaches i (R.board.pin a) ∧ R.board.pin (!a) = e₀ l.y at hp
    refine ⟨hc _ _ ?_,hc _ _ ?_⟩
    · rw [hm.x,hm.pin]
      exact le_trans hp.1 hs
    rw [hm.y,hm.pin,hp.2,hm.ordinary.self]
    exact Nat.zero_le _

theorem Map.jump (hy : middle R.mid x y s) : d₀ (π x) (π y) = 0 := by
  rcases s with _|a
  · rw [show x = y from hy,R.metric.self]
  obtain ⟨rfl,rfl⟩ := hy
  rw [hm.pin,hm.pin,hm.pinch]

end Rules
end Passage
end AH.Census.Group.Heat.Motion
