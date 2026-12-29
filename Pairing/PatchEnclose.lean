module

public import Pairing.PatchCover

/-! # Every clock slot in the two bands is enclosed at all sites of the common region -/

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
variable {B₁ B₂ : Type} [Fintype B₁] [Fintype B₂] {d₁ : B₁ → B} {d₂ : B₂ → B}
  {S₁ S₂ : Finset (Coord n)}

variable {U₀ : RawKey X n}
local notation "🔶" => (keyFlux I v₁ v₂ U₀)

local notation "𝔝" => (ChartCover δ S A T L v a₁ a₂ v₁ v₂ t U μ β U₀ d₁ d₂ S₁ S₂ Zone)

theorem ChartCover.enclosed (h : 𝔝) (hx : Zone x) :
    encloses (fixedStock δ T 🅙 🅚 🔶 Zone) S₁ x ∧ encloses (fixedStock δ T 🅙 🅚 🔶 Zone) S₂ x := by
  obtain ⟨hl,hr⟩ := h.cuts v (.inr (.inl rfl))
  constructor
  · intro u hu
    obtain ⟨ha,hb⟩ := (h.lo.exacts u).mp hu
    exact h.scans.cover hx ((pins_strict X I (h.cuts v₁ (.inl rfl)).1).trans_le ha)
      (hb.le.trans ((pins_strict X I).monotone hr))
  intro u hu
  obtain ⟨ha,hb⟩ := (h.hi.exacts u).mp hu
  exact h.scans.cover hx ((pins_strict X I hl).trans_le ha)
    (hb.le.trans ((pins_strict X I).monotone (h.cuts v₂ (.inr (.inr rfl))).2))

end AH.Census.Group.Heat.Motion.Passage
