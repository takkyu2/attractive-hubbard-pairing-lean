module

public import Pairing.FaceNumber
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading all sites of disjoint cells through the same face -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

open AH.Census.Group
variable {b : Bin n} {z : State J n} {R : Tape n J} {x y : Bits J} {r u v : ℝ}

open Spectral Swarm
variable {L w : ℕ} [NeZero w] (g : Grid δ L) {A : Finset X}
    {ρ : ℝ} (hw : 4*w ≤ L) (hA : Swarm.Separate g w A)
local notation "V₀" => (Subtype (fun z => z ∈ A) × Torus I (4*w))
local notation "W₀" => (4*(w:ℝ))^Fintype.card I
local notation "S₀" => Swarm.size A w (Fintype.card I) ρ
def places : V₀ ↪ X where
  toFun z := Cell.box g (4*w) z.1.val z.2
  inj' := by
    rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,hy⟩,j⟩ he
    change Cell.box g (4*w) x i = Cell.box g (4*w) y j at he
    have hxy := hA x hx y hy _ ⟨i,rfl⟩ ⟨j,he.symm⟩
    subst y
    rw [Cell.box_inj g hw x he]
local notation "g₀" => places g hw hA
local notation "p₀" => Real.exp (-S₀/10^20)

omit [Fintype X] [AddCommGroup X] in
theorem places_size :
    (Fintype.card V₀ : ℝ) = A.card*W₀ := by
  rw [Fintype.card_prod,Fintype.card_coe,Spectral.torus_card]
  push_cast
  rfl

omit [Fintype X] [AddCommGroup X] in
theorem size_eq : S₀ = ρ*Fintype.card V₀ := by rw [places_size,Swarm.size]; ring

theorem charge (z : Fock X) :
    potential (Swarm.mask g w A) z =
      tallyBits (z.1 ∘ g₀) + tallyBits (z.2 ∘ g₀) := by
  rw [mask_potential g hw,tallyBits,tallyBits,← sum_add_distrib,Fintype.sum_prod_type]
  rw [← sum_attach]
  rfl

omit [Fintype X] [AddCommGroup X] in
theorem dead (hr : ρ ≤ 1) :
    Real.exp (-(Fintype.card V₀:ℝ)) ≤ p₀ := by
  rw [Real.exp_le_exp,size_eq]
  have hj := Nat.cast_nonneg (α := ℝ) (Fintype.card V₀)
  linarith only [hj,mul_le_mul_of_nonneg_right hr hj]

end AH.Census.Face
