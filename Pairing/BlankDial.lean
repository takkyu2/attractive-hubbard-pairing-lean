module

public import Pairing.BlankReady
public import Pairing.PulseSelect

/-! # A change of colours does not change the jump prices or subslot probabilities -/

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

variable {b : Bin n}
local notation "α₂" => (scanDial j S T' t β h)
variable (hc : sameClock T T') (hd : Layout S A)
include hc
omit [Fintype X] [AddCommGroup X] [Fintype B] [Nonempty J] in
theorem choose_clock (hs : b.indices ⊆ S) (k k' : J) (i : Fin b.len) :
    chooseTime T b (projected j S T) k k' t β h i =
    chooseTime T' b (projected j S T') k k' t β h i := by
  simp only [chooseTime,same_choices hs hc,same_live hs hc,same_price hs hc]

include hd
omit [Fintype X] [Fintype I] in
theorem rate_clock (l : Steps w) :
    rate α₁ A δ x w l = rate α₂ A δ x w l := by
  exact same_price (e := j) (hd.sub l.val) hc _ _ _

omit [Fintype X] [Fintype I] in
theorem timing_clock : timing α₁ A δ x w z = timing α₂ A δ x w z := by
  refine prod_congr rfl fun l _ => ?_
  exact choose_clock (j := j) hc (hd.sub l.val) _ _ _

omit [Fintype X] [Fintype I] in
theorem accurate_clock : Accurate α₁ A δ u η x w ↔ Accurate α₂ A δ u η x w := by
  simp only [Accurate,rate_clock hc hd]

end Passage
end AH.Census.Group.Heat.Motion
