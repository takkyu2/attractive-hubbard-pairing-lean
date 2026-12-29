module

public import Pairing.PatchMetric

/-! # No false cross links between moves certified by different local records -/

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

variable (a : FamilyScans δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β ψ Zone)
local notation "🅹" => (Piece.regular ((dilate t U)^51))
local notation "🅺" => (lines δ t U μ β T)

namespace FamilyScans
include a

theorem regular (hp : P ∈ 🅰) :
    (Common I T P ∧ nextTo δ P.upper.site P.lower.site) ∧ 🅹 (P.tile 🅺) := by
  obtain ⟨f⟩ := a.2 _ (fixedMoves.near hp P.leg_upper)
  have h := f.read a.1 hp P.leg_upper (.inl rfl)
  have hk := staticPool.sub h
  obtain ⟨hc,he⟩ := movePool.common hk
  have hg := f.stored (.inl rfl) (signedMoves.window (fixedMoves.sign hp) P.leg_upper)
  refine ⟨⟨⟨hc.upper.copy f.clock,hc.lower.copy f.clock,hc.up,hc.down⟩,he⟩,?_⟩
  rw [← f.clock.same_lines]
  exact (mem_filter.mp hg).2.2 P hk P.leg_upper

theorem cross : CrossFree δ T 🅰 := by
  intro P hp Q hq hn
  refine or_iff_not_imp_right.mpr fun ha => ?_
  have he := of_not_not ha
  obtain ⟨f⟩ := a.2 _ (fixedMoves.near hp P.leg_upper)
  have h := f.read a.1 hp P.leg_upper (.inl rfl)
  have h' := f.read a.1 hq Q.leg_lower he
  exact or_iff_not_imp_right.mp ((f.flow a.1).cross P h Q h' hn) ha

end FamilyScans

end AH.Census.Group.Heat.Motion.Passage
