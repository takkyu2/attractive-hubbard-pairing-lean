module

public import Pairing.ClockOverlap
public import Pairing.RideMeridian
public import Pairing.TrioSamples
public import Pairing.TrioCuts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two reserved bins flanking each reading protect every port -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "𝓢₇" => F.full.indices

variable {K k h r : ℕ} {V V' : Finset (Fin (side n))} {P' : Finset (Coord n)}
    {X I : Type} [AddCommGroup X] {δ : I → X} {W : Finset X}
    {T : Record X (side n)} {t' U μ β η : ℝ} {x' : X}
local notation "𝚨" => Parcel.home W
local notation "𝚩" => (fun _ : ↥W => ())
local notation "𝚪" => (Equipped 𝚨 δ 𝚩 () 𝓢₇ 𝓓₇ F.reserved V T K L h t' U β η)
local notation "𝚫" => (slideTime 𝓢₇ (2*L))
local notation "𝚬" => (fun y => Bin.later (F.bins y) (2*L))
local notation "𝚭" => (Equipped 𝚨 δ 𝚩 () 𝚫 𝚬 P' V' T K L h t' U β η)
local notation "𝚮" => (Cleared δ 𝓢₇ 𝓓₇ T L)

variable {F} (z : Reading F i j k r)

theorem Reading.inside : Wire.zIndex n z.row ∈ 𝓢₇ := by
  apply F.slot_in (z.post,some false)
  rw [F.mem,← z.right,F.first]
  have := F.pos
  simp only [extent,le_refl,true_and]
  omega

theorem Reading.nearby (hl : L ≤ F.edge) (hu : Wire.zIndex n u ∈ (F.bins x).indices)
    (ha : u.val < z.row.val+2*L) (hb : z.row.val < u.val+2*L) :
    (F.bins x).indices ⊆ F.reserved := by
  by_cases hv : u.val < z.row.val
  · have he := z.left
    rw [F.last,extent] at he
    have hx : x = (z.pre,some true) := F.unique hu ((F.mem _ _).mpr (by
      simp only [extent]
      omega))
    rw [hx]; exact F.reserved_in _ _
  have he := z.right
  rw [F.first] at he
  have hx : x = (z.post,some false) := F.unique hu ((F.mem _ _).mpr (by
    simp only [extent]
    omega))
  rw [hx]; exact F.reserved_in _ _

theorem twin_marks (h₀ : 𝚪) (h₁ : 𝚭) (hp : 0 < L) (he : 2*L ≤ F.edge)
    (hx : x' ∈ W) : closeMarks 𝓢₇ T L x' :=
  (F.ribbon hp (by omega)).overlap (fun b => by have := (F.length_bound b).1; omega)
    (j := (⟨x',hx⟩ : ↥W)) rfl h₀.seen.clean.read.pins h₁.seen.clean.read.pins

include z in
theorem Reading.cleared (h₀ : 𝚪) (h₁ : 𝚭) (hp : 0 < L) (he : 2*L ≤ F.edge)
    (hx : innerSite δ W x') : 𝚮 z.row x' :=
  ⟨z.inside,twin_marks h₀ h₁ hp he hx.1,W,hx,fun b _ hu ha hb => of_not_not fun hn =>
    h₀.still ⟨_,F.slot_in b,z.nearby (by omega) hu ha hb,hn⟩⟩

end AH.Census.Group.Trio
