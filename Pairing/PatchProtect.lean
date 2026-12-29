module

public import Pairing.PatchGuards

/-! # Unlinkability of each assembled move and any nearby protected cut -/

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
local notation "🅰" => (fixedMoves δ T 🅙 🅚 ψ Zone)
local notation "🅱" => (fixedStock δ T 🅙 🅚 ψ Zone)
local notation "🅴" => (fun w => w = v₁ ∨ w = v ∨ w = v₂)

variable (a : FamilyScans δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β ψ Zone)

local notation "🅾" => (Fixed δ T t U μ β 🅱 🅰 ports L)
local notation "🔅" => (AllPorts ports (fun s => s ∈ 🅱 ∧ ∃ w, 🅴 w ∧ holdsAt s (π₀ w, Span.site s)))

namespace FamilyScans
include a

theorem protects (hp : P ∈ 🅰) (hu : P.leg d) (hs : s ∈ 🅱)
    (hw : 🅴 w) (hh : holdsAt s (π₀ w,s.site)) : unlinkable δ T s d := by
  by_cases ha : Photo.adjacent δ s.site d.site
  · obtain ⟨hb,hx⟩ := fixedStock.inside hs
    obtain ⟨f⟩ := a.2 _ hx
    have hq := f.read a.1 hp hu ha
    have hc : Cool δ S A f.record L t U μ β s :=
      ⟨f.stored (.inl rfl) hb,w,hh,f.clear _ (f.nearby (.inl rfl)) _ (.inr (.inr hw))⟩
    exact shift_unlinkable f.clock (.inl (hc.separate (staticPool.sub hq) hu ha))
  exact .inr ha

theorem avoids (hp : P ∈ 🅰) (hs : (fun s => s ∈ 🅱 ∧ ∃ w, 🅴 w ∧ holdsAt s (π₀ w, Span.site s)) s) :
    unlinkable δ T P.upper s ∧ unlinkable δ T s P.lower := by
  obtain ⟨hg,w,hw,hh⟩ := hs
  have he := a.protects hp P.leg_upper hg hw hh
  exact ⟨he.imp (fun h => h.symm) (mt flip_adjacent),a.protects hp P.leg_lower hg hw hh⟩

theorem fixed (hc : 🔅) : 🅾 := by
  obtain ⟨he,hl,hg,hf⟩ := hc
  refine ⟨fun _ h => (fixedStock.inside h).1.1,fun _ h => a.size h,
    ⟨fun i => (he i).1,fun j => (hl j).1,fun b => (hg b).1,fun b => (hf b).1⟩,
    fun _ hp _ _ _ _ h => fixedMoves.pack hp h,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ hp => (a.regular (trim_mem.mp hp).1).1
  · exact fun _ hp => (a.regular (trim_mem.mp hp).1).2
  · exact fun _ hp _ hq => a.cross _ (trim_mem.mp hp).1 _ (trim_mem.mp hq).1
  · exact fun _ hp i => (a.avoids (trim_mem.mp hp).1 (he i)).1
  · exact fun _ hp j => (a.avoids (trim_mem.mp hp).1 (hl j)).2
  exact fun _ hp b => ⟨(a.avoids (trim_mem.mp hp).1 (hf b)).1,
    (a.avoids (trim_mem.mp hp).1 (hg b)).2⟩

end FamilyScans

end AH.Census.Group.Heat.Motion.Passage
