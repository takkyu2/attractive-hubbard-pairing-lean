module

public import Pairing.PatchBalance
public import Pairing.RideVisits

/-! # Local records realizing a common balance on two successive neighborhoods -/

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

structure LocalScan (δ : I → X) (S : Finset (Coord n)) (A : B → Bin n) (T : Record X (side n))
    (L : ℕ) (v : Fin (side n)) (S₀ : Finset (Coord n)) (a₁ a₂ v₁ v₂ : Fin (side n))
    (t U μ β : ℝ) (ψ : Strip X I (side n) → ℝ) (x : X) where
  record : Record X (side n)
  erased : Finset X
  area : X → Prop
  wide : ∀ y, Photo.adjacent δ x y → ∀ z, Photo.adjacent δ y z → area z
  clock : sameClock record T
  cover : ∀ y, area y → ∀ u, pinSlot X I a₁ < u → u ≤ pinSlot X I a₂ → (u,y) ∈
    Pulse.covered (guardStock δ S A record L t U μ β)
  clear : ∀ y, area y → ∀ w, w = a₁ ∨ w = a₂ ∨ w = v₁ ∨ w = v ∨ w = v₂ → Cleared δ S A record L w y
  law : ∀ s ∈ guardStock δ S A record L t U μ β, area s.site →
    flowAt (staticPool δ S A record L v S₀ erased) s = ψ s

def FamilyScans (δ : I → X) (S : Finset (Coord n)) (A : B → Bin n) (T : Record X (side n))
    (L : ℕ) (v : Fin (side n)) (S₀ : Finset (Coord n)) (a₁ a₂ v₁ v₂ : Fin (side n))
    (t U μ β : ℝ) (ψ : Strip X I (side n) → ℝ) (Zone : X → Prop) :=
  Simple δ ∧ ∀ x, border δ Zone x →
    Nonempty (LocalScan δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β ψ x)

end AH.Census.Group.Heat.Motion.Passage
