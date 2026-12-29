module

public import Pairing.WipeFare
public import Pairing.TollJoined

/-! # Simultaneous acceptance of all the registered timed rows -/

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

variable {Ω : Type} {g : Spectral.Grid δ L} {T T' : Record X (side n)}
    {R : Rules g A A' ι Y J J' Ω} {a : Dial n X J} {F : Traffic B X} {w₀ : Word B I}
local notation "𝙈" => R.table m σ D H η
variable {K K' : Type} [Nonempty K] [Nonempty K'] {M : RouteMenu A A' X K K'}
local notation "𝙄" => M.issued g m σ D H η
local notation "𝙎" => M.Matches R m σ D H η
open Pulse
variable {S₁ S₂ : Finset (Coord n)} {φ : Node X I (side n) → ℝ}
    {base : Finset (Block X I n)} {V : X → Prop} {D₀ : Set (Itinerary X)}
local notation "𝙢" => (itinerary δ (first A) (first A'))
local notation "𝙤" => (ShownRow A A' δ T' R.mid 𝙄)
local notation "𝙙" => (fun i => 𝙢 (R.x i) (R.y (r i)) (Sigma.fst (f₀ i)))
variable {T₀ : Record X (side n)} {L₀ : ℕ}
local notation "𝙫" => (pinCheck A A' δ T₀ 𝙄)
local notation "𝙬" => rawList A A' δ R.mid 𝙫 none T'
local notation "𝙯" => Roll.Background.inside (Tolls.graph (Table.tolls 𝙈)) (Table.weight 𝙈) (line r (Label.shut ι)) f₀ univ
variable (h : RoadTests R T S₁ S₂ L₀ φ base V σ D H)
include h

theorem RoadTests.inside [Fintype ι] [Fintype Y] (hm : 𝙎) (hη : 0 < η)
    (hx : Injective R.x) (hc : sameClock T' T₀)
    (hu : wipe A A' 𝙬 T' = paint I T φ)
    (hv : ∀ i, 𝙤 (R.x i) (R.y (r i)) none (f₀ i)) : 𝙯 := by
  apply (𝙈).tolls.allowed (.inl rfl)
  · intro i _
    have hi : 𝙙 i ∈ 𝙬 := ⟨_,_,none,_,(hv i).step,(hv i).checked hc,.inl rfl,rfl⟩
    exact h.admission hm hη hu hi (hv i)
  intro i _ j _ hn
  exact (hv i).step.joint_of_ne (hv j).step h.simple
    (rank_first h.front) (rank_first h.rear) (hx.ne hn)

theorem RoadTests.entry (hm : 𝙎) (hc : sameClock T T₀) :
    Table.Recorder.EntryTest 𝙈 T 𝙫 := by
  apply hm.entry hc
  · rw [h.early]
    exact Road.edges
  rw [h.late]
  exact Road.edges

end Passage
end AH.Census.Group.Heat.Motion
