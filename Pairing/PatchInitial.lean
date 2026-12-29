module

public import Pairing.PatchFlux

/-! # Initial law for a reconstructed background with the two actual endpoint sets -/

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

variable (a : FamilyScans δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β ψ Zone)

local notation "🅽" => (terminals I α γ mid (π₀ v₁) (π₀ v) (π₀ v₂))
local notation "🔆" => (Sockets I T ports 🅽)

variable {O R : Set X} {φ' : Node X I (side n) → ℝ}
local notation "🆃" => (remainingFlux φ (Set.range α) (Set.range γ) v₁ v₂)
local notation "🆄" => (FamilyScans δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β 🆃 Zone)
local notation "🆅" => (fixedStock δ T 🅙 🅚 🆃 Zone)
local notation "🆆" => (fixedMoves δ T 🅙 🅚 🆃 Zone)

variable {B₁ B₂ : Type} [Fintype B₁] [Fintype B₂] {d₁ : B₁ → B} {d₂ : B₂ → B}
  {S₁ S₂ : Finset (Coord n)}

variable [Fintype ι] [Fintype Y]

theorem total_flux (hx : Injective α) (hy : Injective γ) (hp : 🔆) (hs : uncolored I T s) :
    🆃 s = gradient φ s - ((∑ y, Pulse.unit s (ports.late y)) -
      ∑ i, Pulse.unit s (ports.early i)) := by
  rw [remainingFlux,cutFlux.total hy hp.late hs,cutFlux.total hx hp.early hs]

theorem FamilyScans.initial (h : 🆄) (hx : Injective α) (hy : Injective γ)
    (hp : 🔆) : InitialLaw 🆅 🆆 ports φ := by
  intro s hs
  have he := h.balance hs
  rw [total_flux hx hy hp (fixedStock.inside hs).1.1] at he
  exact (sub_eq_iff_eq_add.mp he.symm)

end AH.Census.Group.Heat.Motion.Passage
