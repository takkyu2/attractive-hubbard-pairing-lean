module

public import Pairing.DriveScore
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closed table entries lift to the physical torus -/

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
local notation "M₀" => (R.table m σ D H η)
local notation "W₀" => Table.weight M₀ i l

variable [NeZero L]
omit [Fintype X] in
theorem lift_closed (hv : W₀ v ≠ 0) (hl : l.s = none) (hL : 16*(D*σ) ≤ L) (o : X) (i₀ : I) :
    Assigned.From L (Cell.coord g o (R.x i) i₀).val (Cell.coord g o (R.y l.y) i₀).val
      (netChange v i₀) := by
  have h := ((M₀).supported hv).2
  have hm : middle R.mid v.1.1 v.1.2.1 l.s := h.1
  rw [hl] at hm
  change v.1.1 = v.1.2.1 at hm
  have ha : dest δ v.1.2.2.1 = v.1.1 - R.x i := h.2.1
  have hb : dest δ v.1.2.2.2 = R.y l.y - v.1.2.1 := h.2.2
  apply Mosaic.from_words g (R.paid hv).2.1.1 (R.paid hv).2.2.1.1 _ hL
  rw [ha,hb,hm]
  abel

end Rules
end Passage
end AH.Census.Group.Heat.Motion
