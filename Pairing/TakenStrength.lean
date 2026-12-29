module

public import Pairing.QuietBill
public import Pairing.ClassicalClock
import Mathlib.Tactic.Positivity

/-! # Charging contact only at the destinations visited by the deleted paths -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
local notation "𝒵" => allocated e I F c S D T L

def taken (E : Finset (Deck e I F c S D T L)) (j k : J) (v : Coord n) :=
  ∑ z ∈ 𝒵 j false, ∑ w ∈ 𝒵 k true, if w ∈ E then
    if v ∈ schedule T z.val ∩ schedule T w.val then
      ((schedule T z.val ∩ schedule T w.val).card : ℝ) else 0
    else 0

variable (E : Finset (Deck e I F c S D T L))

theorem taken_le (j k : J) (v : Coord n) :
    taken E j k v ≤ strength e I F c S T L j k v := by
  rw [strength_formula (I := I) (e := e) (F := F) (c := c) (S := S)
    (T := T) (L := L) (D := D) (j := j) (k := k) (v := v),taken]
  refine sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
  by_cases h : w ∈ E
  · rw [ite_eq_left h]
  rw [ite_eq_right h]
  split <;> positivity

theorem taken_sum (j k : J) :
    ∑ v ∈ S, taken E j k v =
      ∑ z ∈ 𝒵 j false, ∑ w ∈ 𝒵 k true,
        if w ∈ E then ((schedule T z.val ∩ schedule T w.val).card : ℝ)^2 else 0 := by
  unfold taken
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases hw : w ∈ E
  · have hh : S.filter (fun v => v ∈ schedule T z.val ∩ schedule T w.val) =
        schedule T z.val ∩ schedule T w.val := by
      ext x
      rw [mem_filter,and_iff_right_of_imp (fun hv => schedule_subset z (mem_inter.mp hv).1)]
    simp only [ite_eq_left hw]
    rw [← sum_filter,hh,sum_const,nsmul_eq_mul,sq]
  simp only [ite_eq_right hw,sum_const_zero]

theorem taken_eq [Fintype J] (δ : I → X) :
    ∑ j ∈ sites F c, ∑ k ∈ sites F c,
      (if nextTo δ (e j) (e k) then ∑ v ∈ S, taken E j k v else 0) =
      removedContact δ T 𝒜 E := by
  simp_rw [taken_sum]
  simp only [ite_sum_zero]
  rw [assign_both (fun z w : 𝒟 => fun x y =>
    if nextTo δ x y then
      (if w ∈ E then ((schedule T z.val ∩ schedule T w.val).card:ℝ)^2 else 0) else 0)]
  unfold removedContact display
  rw [sum_comm (s := E)]
  apply sum_congr rfl
  intro z _
  have he : E = univ.filter (fun w => w ∈ E) := by ext; simp
  conv_rhs => rw [he,sum_filter]
  apply sum_congr rfl
  intro w _
  cases hz : z.val with
  | move a b => simp [assign,contact]
  | quiet a p =>
    cases hw : w.val with
    | move => cases p <;> simp [assign,contact]
    | quiet b q =>
      by_cases h : w ∈ E
      · cases p <;> cases q <;> simp [assign,contact,h,common_size]
      cases p <;> cases q <;> simp [assign,h]

end AH.Census.Group
