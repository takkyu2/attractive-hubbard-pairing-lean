module

public import Pairing.PulseRead
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Existence of the two sets of ordinary moves on unchanged clocks -/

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
local notation "α₁" => scanDial j S T t β h

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

def housed (a : Dial n X J) (A : B → Bin n) (δ : I → X)
    (T' : Record X (side n)) (S : Finset (Coord n)) (t β : ℝ) (x : X) (w : Word B I) :=
  a = scanDial a.e S a.T t β a.h ∧ Layout S A ∧ (∀ i, Straight (A i)) ∧
    sameClock a.T T' ∧ strand a.e (fun _ => ()) () A δ x w

omit [Fintype X] [Fintype I] [Nonempty J] in
theorem house (hw : strand j F c₀ A δ x w) (r : Ribbon S A L) (hc : sameClock T T') :
    housed α₁ A δ T' S t β x w := by
  refine ⟨rfl,r.fill.1,r.straight,hc,?_⟩
  intro l
  obtain ⟨⟨a,ha,_⟩,⟨a',ha',_⟩⟩ := hw l
  exact ⟨⟨a,ha,rfl⟩,⟨a',ha',rfl⟩⟩

theorem housed.realize (ha : housed a A δ T' S t β x w) (hz : timing a A δ x w z ≠ 0) :
    ∃! V : Finset (Block X I n), copy a A δ T' S t β x w z V := by
  obtain ⟨he,hd,hb,hc,hw⟩ := ha
  rw [he] at hz
  obtain ⟨f,hf⟩ := spell (I := I) hb hz
  have hp : copy a A δ T' S t β x w z (univ.image f) := ⟨he,hd,hc,hw,f,hf,rfl⟩
  exact ⟨_,hp,fun _ hv => hv.unique hp⟩

theorem realize_both (ha : housed a A δ T' S t β x v.1.2.2.1)
    (hb : housed a' A' δ T' S' t β v.1.2.1 v.1.2.2.2)
    (hz : timing a A δ x v.1.2.2.1 v.2.1 ≠ 0)
    (hz' : timing a' A' δ v.1.2.1 v.1.2.2.2 v.2.2 ≠ 0) :
    ∃! V : Finset (Block X I n), written a a' A A' δ T' S S' t β x v V := by
  obtain ⟨W,hw,_⟩ := ha.realize hz
  obtain ⟨W',hw',_⟩ := hb.realize hz'
  have hh : written a a' A A' δ T' S S' t β x v (W ∪ W') := ⟨_,_,hw,hw',rfl⟩
  exact ⟨_,hh,fun _ hv => hv.unique hh⟩

theorem copy.transport (hc : copy a A δ T' S t β x w z V) (hg : sameClock T' T) :
    copy a A δ T S t β x w z V :=
  ⟨hc.1,hc.2.1,fun i x => (hc.2.2.1 i x).trans (hg i x),hc.2.2.2⟩

theorem written.transport (hc : written a a' A A' δ T' S S' t β x v V)
    (hg : sameClock T' T) : written a a' A A' δ T S S' t β x v V := by
  obtain ⟨_,_,ha,hb,rfl⟩ := hc
  exact ⟨_,_,ha.transport hg,hb.transport hg,rfl⟩

end Passage
end AH.Census.Group.Heat.Motion
