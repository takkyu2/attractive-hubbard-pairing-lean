module

public import Pairing.ParkWalk
public import Pairing.ParkType
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An exponential count of correction types based at a given site -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

open Tie (Off Kit Dial)
variable {G : Dial (Bond n)}

variable {J : Finset (Piece n)} {i j : Piece n} {p : Bond n → Off}

def catalogue (x : Site n) (r : ℕ) :=
  ((trail x (2*r)).filter fun P => P.card = r).biUnion fun P =>
    (incident P).powerset.image (Prod.mk P)

theorem catalogue_le (x : Site n) (r : ℕ) : (catalogue x r).card ≤ 1296^r := by
  have he : 1296^r = (9:ℕ)^(2*r) * 2^(4*r) := by rw [pow_mul,pow_mul,← mul_pow]; norm_num
  rw [catalogue,he]
  apply card_biUnion_le.trans
  have hf (P : Finset (Site n)) (hp : P ∈ (trail x (2*r)).filter fun P => P.card = r) :
      ((incident P).powerset.image (Prod.mk P)).card ≤ 2^(4*r) := by
    apply card_image_le.trans
    rw [card_powerset,← (mem_filter.mp hp).2]
    exact Nat.pow_le_pow_right (by decide) (incident_size P)
  apply (sum_le_sum hf).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans (trail_size ..))

def based (x : Site n) (r : ℕ) :=
  univ.filter fun i : Piece n => x ∈ zone i ∧ size i = r

@[simp] theorem based_iff : i ∈ based x r ↔ x ∈ zone i ∧ size i = r := by
  simp [based]

theorem based_card (x : Site n) (r : ℕ) : (based x r).card ≤ 1296^r := by
  have hs : (based x r).image Subtype.val ⊆ catalogue x r := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hx,hr⟩ := based_iff.mp hi
    rw [← hr]
    exact mem_biUnion.mpr ⟨zone i,mem_filter.mpr ⟨(linked_zone i).walk hx,rfl⟩,
      mem_image.mpr ⟨taken i,mem_powerset.mpr (incident_sub i),rfl⟩⟩
  rw [← card_image_of_injective (based x r) Subtype.val_injective]
  exact (card_le_card hs).trans (catalogue_le ..)

theorem size_pos (i : Piece n) : 0 < size i := card_pos.mpr (linked_zone i).1
theorem size_le (i : Piece n) : size i ≤ Fintype.card (Site n) := card_le_univ _
theorem taken_card (i : Piece n) : (taken i).card ≤ 4*size i :=
  (card_le_card (incident_sub i)).trans (incident_size _)

end AH.Park
