module

public import Pairing.PatchInitial
public import Pairing.RideObserved

/-! # Recovery of the three clock cuts in the reconstructed region -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}
local notation "π₀" => pinSlot X I

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

local notation "🅙" => (π₀ a₁)
local notation "🅚" => (π₀ a₂)
variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}

variable {Zone : X → Prop}

variable {v₁ v₂ : Fin (side n)}
local notation "🅱" => (fixedStock δ T 🅙 🅚 ψ Zone)
local notation "🅴" => (fun w => w = v₁ ∨ w = v ∨ w = v₂)

variable (a : FamilyScans δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β ψ Zone)

local notation "🔈" => (fun w => a₁ < w ∧ w ≤ a₂)

variable {O R : Set X} {φ' : Node X I (side n) → ℝ}

variable {B₁ B₂ : Type} [Fintype B₁] [Fintype B₂] {d₁ : B₁ → B} {d₂ : B₂ → B}
  {S₁ S₂ : Finset (Coord n)}

namespace FamilyScans
include a
theorem cover (hx : Zone x) (hl : 🅙 < u₀) (hr : u₀ ≤ 🅚) :
    (u₀,x) ∈ Pulse.covered 🅱 := by
  obtain ⟨f⟩ := a.2 x ⟨x,hx,.inl rfl⟩
  obtain ⟨d,hd,hh⟩ := f.cover x (f.wide _ (.inl rfl) _ (.inl rfl)) u₀ hl hr
  have he : d.site = x := (holds_iff.mp hh).1
  subst x
  exact ⟨d,fixedStock.center ⟨(guardStock.gaps hd).copy f.clock,u₀,hl,hr,hh⟩ hx,hh⟩

theorem through (hx : Zone x) (hl : 🅙 < u₀) (hr : u₀ < 🅚) :
    Pulse.through 🅱 (u₀,x) := by
  have hh : u₀.val+1 ≤ (🅚).val := hr
  let k : Stamp (side n) (Sweep.width X I) := ⟨u₀.val+1,hh.trans_lt (🅚).isLt⟩
  exact ⟨a.cover hx hl hr.le,(k,x),a.cover hx (hl.trans (show u₀ < k from Nat.lt_succ_self _)) hh,rfl,rfl⟩

theorem observed (r : Ribbon S A L) (h : a₁ < a₂) (hx : Zone x) : Observed T A x := by
  obtain ⟨f⟩ := a.2 x ⟨x,hx,.inl rfl⟩
  obtain ⟨d,hd,hh⟩ := f.cover x (f.wide _ (.inl rfl) _ (.inl rfl)) 🅚 (pins_strict X I h) le_rfl
  have he : d.site = x := (holds_iff.mp hh).1
  rw [← he]
  exact Observed.transport f.clock (guardStock.observed r hd)

theorem port (hx : Zone x) (hw : 🅴 w) (ht : 🔈 w) :
    ∃ s, Pulse.shows I T s (π₀ w,x) ∧ (fun s => s ∈ 🅱 ∧ ∃ w, 🅴 w ∧ holdsAt s (π₀ w, Span.site s)) s := by
  obtain ⟨s,hs,h⟩ := a.cover hx (pins_strict X I ht.1) ((pins_strict X I).monotone ht.2)
  have he : s.site = x := (holds_iff.mp h).1
  subst x
  exact ⟨s,⟨(fixedStock.inside hs).1.1,h⟩,hs,w,hw,h⟩

end FamilyScans

end AH.Census.Group.Heat.Motion.Passage
