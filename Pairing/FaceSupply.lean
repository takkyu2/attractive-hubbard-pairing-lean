module

public import Pairing.FaceStock
import Mathlib.Tactic.Positivity

/-! # From stationary box readings to actual lower and upper occupancy controls -/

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
local notation "S₀" => Swarm.size A w (Fintype.card I) ρ

open Sweep Wick.Clock
variable (T : Record X (side n)) (a₀ : Fin (side n))
local notation "o₀" => onSpan (finePins I T) (pinSlot X I a₀)

open Sweep.Panel

theorem readings.stocks {i : I} {N : ℕ} (h : readings g w t U μ β ρ i N)
    (ha : A.Nonempty) (hw' : 4*w ≤ L) (hA' : Swarm.Separate g w A)
    (r : Bool) (E : Finset (Record X (side n))) (hn : N = side n)
    (he : side n = m+m) (hp : 0 < b.len)
    (ht : duration b.indices (β*scale t U) ≤ readDelay (Fintype.card I:ℝ) (ρ/10^20))
    (hcopy : ∀ T ∈ E, ∀ z ∈ A, ∀ x, Covers g w z x →
      copied b T x (present I T a₀ x))
    (hab : ∀ T ∈ E, ∀ z ∈ A, abnormal g T a₀ r w ρ z) :
    ∑ T ∈ E, original δ t U μ β i T ≤
      8*Z δ t U μ β*Real.exp (-S₀/10^20) := by
  apply h A ha hw' hA' r n m b E hn he hp ht
  intro T hT
  exact ⟨_,stock_stamps g hw' hA' T a₀ (hcopy T hT),stock_outside g hw' hA' T a₀ r (hab T hT)⟩

variable {l' : ℕ} (G : Spectral.Grid δ (side l')) {Y : Finset X}

omit [NeZero w] in
theorem cap_of_stock (hρ : 0 ≤ ρ) (h : ∀ z, (∃ x ∈ Y, Covers G w z x) → ¬abnormal G T a₀ true w ρ z) :
    capped G Y a₀ w (10^12*ρ*W₀) T := by
  intro z
  by_cases he : ∃ x ∈ Y, Covers G w z x
  · exact le_trans (b := ((stock G T a₀ w z).card:ℝ)) (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (subset_univ Y)))) ((lt_of_not_ge (show ¬10^12*ρ*W₀ ≤ ((stock G T a₀ w z).card:ℝ) from h z he)).le)
  have h₀ : Y.filter (fun y => Covers G w z y ∧ o₀ y) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact he ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  rw [h₀,card_empty,Nat.cast_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) hρ) (by positivity)

end AH.Census.Face
