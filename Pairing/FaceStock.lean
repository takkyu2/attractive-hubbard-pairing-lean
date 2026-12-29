module

public import Pairing.FaceSeen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The number of occupied spans in the actual counting boxes -/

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
local notation "W₀" => (4*(w:ℝ))^Fintype.card I
local notation "g₀" => places g hw hA

open Sweep Wick.Clock
variable (T : Record X (side n)) (a₀ : Fin (side n))
local notation "o₀" => onSpan (finePins I T) (pinSlot X I a₀)
local notation "x₀" => (present I T a₀ ∘ g₀)

def stock (w : ℕ) (x : X) :=
  univ.filter fun y => Covers g w x y ∧ o₀ y

def abnormal (r : Bool) (w : ℕ) (ρ : ℝ) (x : X) :=
  if r then 10^12*ρ*(4*(w:ℝ))^Fintype.card I ≤ ((stock g T a₀ w x).card:ℝ)
  else ((stock g T a₀ w x).card:ℝ) ≤ ρ*(4*(w:ℝ))^Fintype.card I/10^20

include hw in
theorem stock_card (x : X) :
    ((stock g T a₀ w x).card:ℝ) =
      ∑ j, bit (present I T a₀ (Cell.box g (4*w) x j)) := by
  rw [← Block.range_sum (Cell.box_inj g hw x) (fun y => bit (present I T a₀ y))]
  have he (y : X) : (if y ∈ Set.range (Cell.box g (4*w) x)
      then bit (present I T a₀ y) else 0) =
      if Covers g w x y ∧ o₀ y then (1:ℝ) else 0 := by
    unfold Covers bit present
    split_ifs <;> simp_all only [decide_eq_true_eq] <;> tauto
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,stock]

theorem stock_sum : (∑ z ∈ A, ((stock g T a₀ w z).card:ℝ)) = tallyBits x₀ := by
  simp only [stock_card g hw T a₀,tallyBits,Fintype.sum_prod_type]
  rw [← sum_attach]; rfl

theorem stock_stamps (h : ∀ z ∈ A, ∀ x, Covers g w z x →
    copied b T x (present I T a₀ x)) :
    stamps b (readout (shown g₀ b.indices) T) x₀ := by
  intro j
  obtain ⟨i,hi,he⟩ := h j.1.val j.1.property (g₀ j) ⟨j.2,rfl⟩
  exact ⟨i,(projected_mark (e := g₀) (j := j) Subset.rfl hi).mpr he⟩

theorem stock_outside (r : Bool) (h : ∀ z ∈ A, abnormal g T a₀ r w ρ z) :
    outside r ρ x₀ := by
  cases r
  · change ∀ z ∈ A, ((stock g T a₀ w z).card:ℝ) ≤ ρ*W₀/10^20 at h
    change low ρ x₀
    rw [low,← stock_sum,places_size]
    exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]; ring)
  change ∀ z ∈ A, 10^12*ρ*W₀ ≤ ((stock g T a₀ w z).card:ℝ) at h
  change high ρ x₀
  rw [high,← stock_sum,places_size]
  exact le_trans (le_of_eq (by rw [sum_const,nsmul_eq_mul]; ring)) (sum_le_sum h)

end AH.Census.Face
