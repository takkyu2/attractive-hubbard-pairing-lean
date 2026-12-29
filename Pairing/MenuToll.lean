module

public import Pairing.MenuDial

/-! # Reconstructing nonzero weight by testing the wall separately -/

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
local notation "𝙅" => 𝙄 (R.x i) (R.y l.y) l.s v
local notation "𝙊" => R.pass m σ D H η i l v

namespace RouteMenu.Matches
variable (h : RouteMenu.Matches M R m σ D H η)
include h

omit [Fintype X] in
theorem receipt (h₁ : BoundaryTimes R.early A) (h₂ : BoundaryTimes R.late A')
    (hv : 𝙃) : 𝙅 := by
  obtain ⟨hp,ha,hb,hg⟩ := R.paid hv
  have hl := ownBand.of_allowed ha h₁
  have hr := ownBand.of_allowed hb h₂
  have hc := h.early i l v.1.2.2.1 ha.1
  have hd := h.late i l v.1.2.1 v.1.2.2.2 ((𝙈).supported hv).2.2.2 hb.1
  unfold issued
  rw [h.firstTime,h.lastTime,h.mid,timed,hc.time,hd.time]
  exact ⟨(h.permit i l).mpr hp,⟨hl.1,hc.accurate.mpr hl.2.1,hl.2.2⟩,
    ⟨hr.1,hd.accurate.mpr hr.2.1,hr.2.2⟩,hg,(mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp (ticket hv).1).1).2⟩

theorem admission (hη : 0 < η) (hv : 𝙅)
    (hs : BinTrip δ (first A) (first A') (recorded I T A) (recorded I T A') R.mid
      (R.x i) (R.y l.y) l.s v.1) (ha : R.early.allowed δ (first A) (R.x i) v.1.2.2.1)
    (hb : R.late.allowed δ (first A') v.1.2.1 v.1.2.2.2) : 𝙃 := by
  unfold issued at hv
  rw [h.firstTime,h.lastTime,h.mid] at hv
  obtain ⟨hp,hl,hr,hg,ht⟩ := hv
  have hc := h.early i l v.1.2.2.1 hl.1
  have hd := h.late i l v.1.2.1 v.1.2.2.2 hs.right hr.1
  have hk : 𝙊 := ⟨(h.permit i l).mp hp,⟨hl.1,ha,hc.accurate.mp hl.2.1⟩,
    ⟨hr.1,hb,hd.accurate.mp hr.2.1⟩,hg⟩
  rw [timed,hc.time,hd.time] at ht
  exact R.admits hη hk ⟨hs.mid,⟨trivial,hs.left⟩,trivial,hs.right⟩ ht

omit [Fintype X] in
theorem entry (hc : sameClock T T') (h₁ : BoundaryTimes R.early A)
    (h₂ : BoundaryTimes R.late A') :
    Table.Recorder.EntryTest 𝙈 T (pinCheck A A' δ T' 𝙄) :=
  ⟨fun _ _ _ hv => pinCheck.individual hc (h.receipt h₁ h₂ hv),
    fun _ _ _ hv => R.exempt hv⟩

end RouteMenu.Matches

end Passage
end AH.Census.Group.Heat.Motion
