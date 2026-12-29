module

public import Pairing.PatchCover

/-! # Restrict the exposed zone to neighborhoods of terminals -/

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

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}

variable {Zone : X → Prop}

variable {v₁ v₂ : Fin (side n)}
variable {B₁ B₂ : Type} [Fintype B₁] [Fintype B₂] {d₁ : B₁ → B} {d₂ : B₂ → B}
  {S₁ S₂ : Finset (Coord n)}

variable {U₀ : RawKey X n}

local notation "𝔝" => (ChartCover δ S A T L v a₁ a₂ v₁ v₂ t U μ β U₀ d₁ d₂ S₁ S₂ Zone)

theorem ChartCover.narrow (h : 𝔝) (hh : ∀ x, W x → Zone x) :
    ChartCover δ S A T L v a₁ a₂ v₁ v₂ t U μ β U₀ d₁ d₂ S₁ S₂ W := by
  refine ⟨h.simple,h.clock,?_,h.cuts,h.ribbon,h.early,h.late,h.lo,h.hi,h.first_two,h.last_two⟩
  rintro x ⟨y,hy,hd⟩
  exact h.charts _ ⟨y,hh _ hy,hd⟩

def terminalCenters (α : ι → X) (γ : Y → X) (p : Bool → X) :=
  univ.filter fun x => x ∈ Set.range α ∨ x ∈ Set.range γ ∨ x ∈ Set.range p

omit [Fintype I] [AddCommGroup X] in
theorem in_centers :
    x ∈ terminalCenters α γ mid ↔ x ∈ Set.range α ∨ x ∈ Set.range γ ∨ x ∈ Set.range mid := by
  simp only [terminalCenters,mem_filter,mem_univ,true_and]

end AH.Census.Group.Heat.Motion.Passage
