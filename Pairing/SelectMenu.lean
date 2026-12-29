module

public import Pairing.SelectProbe

/-! # Endpoint restrictions keep the intrinsic menu on every remaining row -/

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
variable {T₀ : Record X (side n)} {L₀ : ℕ}
local notation "𝙯" => Roll.Background.inside (Tolls.graph (Table.tolls 𝙈)) (Table.weight 𝙈) (line r (Label.shut ι)) f₀ univ

namespace RouteMenu

def narrow (M : RouteMenu A A' X K K') (G : Finset X) : RouteMenu A A' X K K' :=
  { M with permit := fun x y s => x ∈ G ∧ y ∈ G ∧ M.permit x y s }

omit [Fintype X] in
theorem narrow_issued (G : Finset X) : selectRoute 𝙄 G = (M.narrow G).issued g m σ D H η := by
  funext x y s v
  simp only [selectRoute,issued,narrow,and_assoc]

omit [Fintype X] in
theorem Matches.narrow {G : Finset X} (h : 𝙎)
    (hx : ∀ i, R.x i ∈ G) (hy : ∀ j, R.y j ∈ G) :
    (M.narrow G).Matches R m σ D H η := by
  refine ⟨h.mid,h.firstTime,h.lastTime,h.early,h.late,?_⟩
  intro i l
  exact ⟨fun hh => (h.permit i l).mp hh.2.2,
    fun hh => ⟨hx _,hy _,(h.permit i l).mpr hh⟩⟩

end RouteMenu

variable (h : RoadTests R T S₁ S₂ L₀ φ base V σ D H)
include h

theorem RoadTests.selected {G : Finset X} (hm : 𝙎) (hc : sameClock T T₀)
    (hx : ∀ i, R.x i ∈ G) (hy : ∀ j, R.y j ∈ G) :
    Table.Recorder.EntryTest 𝙈 T (selectPins A A' δ T₀ 𝙄 G) := by
  rw [selectPins,RouteMenu.narrow_issued]
  exact h.entry (hm.narrow hx hy) hc

theorem RoadTests.selected_inside [Fintype ι] [Fintype Y] {G : Finset X}
    (hm : 𝙎) (hη : 0 < η) (hc : sameClock T' T₀) (hi : Injective R.x)
    (hx : ∀ i, R.x i ∈ G) (hy : ∀ j, R.y j ∈ G)
    (hu : (selectRaw A A' δ R.mid T₀ 𝙄 G none T').2.2 = paint I T φ)
    (hv : ∀ i, ShownRow A A' δ T' R.mid (selectRoute 𝙄 G) (R.x i) (R.y (r i)) none (f₀ i)) :
    𝙯 := by
  rw [selectRaw,selectPins,RouteMenu.narrow_issued] at hu
  rw [RouteMenu.narrow_issued] at hv
  exact h.inside (hm.narrow hx hy) hη hi hc hu hv

end Passage
end AH.Census.Group.Heat.Motion
