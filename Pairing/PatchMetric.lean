module

public import Pairing.PatchRead

/-! # Uniform duration, size and occupancy bounds for the assembled inventory -/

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
local notation "𝒮" => Sweep.Panel.track T

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

local notation "🅙" => (π₀ a₁)
local notation "🅚" => (π₀ a₂)
variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}

variable {Zone : X → Prop}
local notation "🅧" => (border δ Zone)

variable {v₁ v₂ : Fin (side n)}
local notation "🅰" => (fixedMoves δ T 🅙 🅚 ψ Zone)
local notation "🅱" => (fixedStock δ T 🅙 🅚 ψ Zone)

variable (a : FamilyScans δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β ψ Zone)

namespace FamilyScans
include a

theorem balance (hs : s ∈ 🅱) : flowAt 🅰 s = ψ s := by
  obtain ⟨f⟩ := a.2 _ (fixedStock.inside hs).2
  exact f.total a.1 hs (.inl rfl)

theorem size (hs : s ∈ 🅱) : (𝒮 s).card ≤ 2*L := by
  obtain ⟨hh,hx⟩ := fixedStock.inside hs
  obtain ⟨f⟩ := a.2 _ hx
  rw [← f.clock.same_track]
  exact (mem_filter.mp (f.stored (.inl rfl) hh)).2.1

theorem inside (hs : s ∈ 🅱) (hu : u ∈ 𝒮 s) : Wire.zIndex n u ∈ S := by
  obtain ⟨hh,hx⟩ := fixedStock.inside hs
  obtain ⟨f⟩ := a.2 _ hx
  rw [← f.clock.same_track] at hu
  exact guardStock.inside (f.stored (.inl rfl) hh) hu

theorem visits (x : X) :
    (Finset.filter (fun P => ∃ s, P.leg s ∧ s.site = x) 🅰).card ≤ Fintype.card B := by
  by_cases hx : 🅧 x
  · obtain ⟨f⟩ := a.2 x hx
    refine (card_le_card ?_).trans (staticPool.visits (δ := δ) (S := S) (D := A)
      (T := f.record) (L := L) (v := v) (S₀ := S₀) (E := f.erased) x)
    intro P hp
    obtain ⟨hh,s,hl,rfl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨f.read a.1 hh hl (.inl rfl),s,hl,rfl⟩
  apply le_trans (b := 0) _ (Nat.zero_le _)
  rw [Nat.le_zero,Finset.card_eq_zero]
  ext P
  simp only [notMem_empty,iff_false,mem_filter]
  rintro ⟨hp,s,hl,rfl⟩
  exact hx (fixedMoves.near hp hl)

end FamilyScans

end AH.Census.Group.Heat.Motion.Passage
