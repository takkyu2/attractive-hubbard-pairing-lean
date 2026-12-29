module

public import Pairing.ClockCell
public import Pairing.ClockThrust
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint cancellation outside a single time interval -/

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

local notation "𝓒" => copy a A δ T' S t β x w z V
variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "a₀" => afterAll δ x w
local notation "w₀" => location A δ x w z
local notation "π₀" => pinSlot X I

local notation "𝓧" => (pinSlot X I u₀,x₀)

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "ξ₀" => Wire.zIndex n u₀
local notation "ζ₀" => Pulse.signal

structure Within (X I : Type) [Fintype X] [Fintype I] [AddCommGroup X] (S : Finset (Coord n))
    (l h : Stamp (side n) (Sweep.width X I)) : Prop where
  ordered : l ≤ h
  exacts : ∀ u, Wire.zIndex n u ∈ S ↔ l ≤ pinSlot X I u ∧ pinSlot X I u < h

namespace Within
variable (r : Ribbon S A L) (h₀ : Within X I S τ₀ τ₁)
include r h₀

theorem left (z : Slots A w) (hl : π₀ u₀ < τ₀) : location A δ x w z u₀ = x := by
  have he : before (orderAt A w z) u₀.val = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨i,hi⟩ := marked_time r b z
    have hh := (h₀.exacts _).mp (r.sub (i := b) i.isLt)
    have hu := (pins_strict X I).lt_iff_lt.mp (hl.trans_le hh.1)
    have : orderAt A w z b < u₀.val := (mem_filter.mp hb).2
    rw [hi] at this
    exact (not_lt_of_ge hu.le) this
  simp [location,he,walked]

theorem right (z : Slots A w) (hh : τ₁ ≤ π₀ u₀) : location A δ x w z u₀ = a₀ := by
  have he : before (orderAt A w z) u₀.val = univ := by
    apply eq_univ_iff_forall.mpr
    intro b
    obtain ⟨i,hi⟩ := marked_time r b z
    have ha := (h₀.exacts _).mp (r.sub (i := b) i.isLt)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hi]
    exact (pins_strict X I).lt_iff_lt.mp (ha.2.trans_le hh)
  rw [location,he]; rfl

theorem segment (hc : 𝓒) (hy : dest δ w = y - x) :
    ζ₀ (τ₀,x) 𝓧 + (∑ q ∈ V, thrust q 𝓧) - ζ₀ (τ₁,y) 𝓧 =
      if ξ₀ ∈ S then Wire.pin (w₀ u₀) x₀ else 0 := by
  have hf : a₀ = y := by change x + dest δ w = y; rw [hy,add_sub_cancel]
  simp only [hc.flow r,h₀.exacts,Pulse.signal]
  by_cases hl : τ₀ ≤ π₀ u₀
  · by_cases hh : τ₁ ≤ π₀ u₀
    · rw [h₀.right r z hh,hf]
      simp only [hl,hh,not_lt_of_ge hh,ite_true,ite_false,and_false]; ring
    simp only [hl,hh,lt_of_not_ge hh,ite_true,ite_false,true_and]; ring
  have hh := not_le.mpr ((lt_of_not_ge hl).trans_le h₀.ordered)
  rw [h₀.left r z (lt_of_not_ge hl)]
  simp [hl,hh]

end Within

end Passage
end AH.Census.Group.Heat.Motion
