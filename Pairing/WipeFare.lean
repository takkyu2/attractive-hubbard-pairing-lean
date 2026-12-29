module

public import Pairing.WipeRoad

/-! # Traffic admission on the two bands of a protected physical row -/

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
local notation "𝙃" => Table.weight 𝙈 i l v ≠ 0
variable {K K' : Type} [Nonempty K] [Nonempty K'] {M : RouteMenu A A' X K K'}
local notation "𝙄" => M.issued g m σ D H η
local notation "𝙎" => M.Matches R m σ D H η
open Pulse
variable {S₁ S₂ : Finset (Coord n)} {φ : Node X I (side n) → ℝ}
    {base : Finset (Block X I n)} {V : X → Prop} {D₀ : Set (Itinerary X)}
local notation "𝙠" => wipe A A' D₀ T'
local notation "𝙢" => (itinerary δ (first A) (first A'))
local notation "𝙤" => (ShownRow A A' δ T' R.mid 𝙄)
local notation "𝙘" => reachSize σ D H

structure RoadTests (R : Rules g A A' ι Y J J' Ω)
    (T : Record X (side n)) (S₁ S₂ : Finset (Coord n)) (L₀ : ℕ)
    (φ : Node X I (side n) → ℝ) (base : Finset (Block X I n))
    (V : X → Prop) (σ D H : ℝ) : Prop where
  simple : Simple δ
  front : Ribbon S₁ A L₀
  rear : Ribbon S₂ A' L₀
  disjoint : Disjoint S₁ S₂
  bits : physical I T φ
  early : R.early = Road δ T A φ base V
  late : R.late = Road δ T A' φ base V
  west : Exposed δ T A φ base V
  east : Exposed δ T A' φ base V
  left : ∀ i y, inBox g (reachSize σ D H) (y - R.x i) → V y
  right : ∀ j y, inBox g (reachSize σ D H) (y - R.y j) → V y
  pos : 0 < ∑ b, R.u b
  pos' : 0 < ∑ b, R.u' b
  scale : 0 ≤ D*σ

variable {L₀ : ℕ}
variable (h : RoadTests R T S₁ S₂ L₀ φ base V σ D H)
include h

theorem RoadTests.admission (hm : 𝙎) (hη : 0 < η)
    (hu : 𝙠 = paint I T φ)
    (hi : 𝙢 (R.x i) (R.y l.y) v.1 ∈ D₀)
    (hv : 𝙤 (R.x i) (R.y l.y) l.s v) : 𝙃 := by
  obtain ⟨ma,mb⟩ := rawAt.uniform (D₀ := D₀) h.front h.rear h.disjoint
  have ha := ma.isolate h.simple (rank_first h.front) hv.step.early
    (fun _ _ h₀ => rawAt.start hi h₀)
  have hb := mb.isolate h.simple (rank_first h.rear) hv.step.late
    (fun _ _ h₀ => rawAt.finish hi h₀)
  rw [hu,flags_paint h.bits] at ha hb
  have ht := hv.accept
  unfold RouteMenu.issued at ht
  rw [hm.firstTime,hm.lastTime] at ht
  obtain ⟨_,hl,hr,_⟩ := ht
  apply hm.admission hη hv.accept hv.step
  · rw [h.early]
    apply ha.permits h.west hl.2.2
    intro k
    exact h.left i _ (solo_region g hl.1 R.time h.pos (still g h.scale _) (le_refl 𝙘) k).1
  rw [h.late]
  apply hb.permits h.east hr.2.2
  intro k
  have hk : inBox g (D*σ) (v.1.2.1 - R.y l.y) := by
    rw [← neg_sub,← hv.step.right]
    exact (solo.last g hr.1).neg g
  exact h.right l.y _ (solo_region g hr.1 R.time' h.pos' hk (le_refl 𝙘) k).1

end Passage
end AH.Census.Group.Heat.Motion
