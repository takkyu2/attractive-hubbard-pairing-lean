module

public import Pairing.ParkUnique
import Mathlib.Tactic.Abel

/-! # Reconstructing the list of repairs from the input and the set of frozen edges -/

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

def roster (h : ℕ) (F : Finset (Bond n)) (u : Field n) :=
  univ.filter fun i : Piece n => Island (area h u) (zone i) ∧ taken i = incident (zone i) \ F

def updated (m h : ℕ) (F : Finset (Bond n)) (u : Field n) :=
  u + ∑ i ∈ roster h F u, grad n (fix (zone i) (taken i) m u)

@[simp] theorem roster_mem :
    i ∈ roster h F u ↔ Island (area h u) (zone i) ∧ taken i = incident (zone i) \ F := by
  rw [roster,mem_filter,and_iff_right (mem_univ _)]

theorem roster_distinct (hi : i ∈ roster h F u) (hj : j ∈ roster h F u) (hne : i ≠ j) :
    aside (zone i) (zone j) := by
  obtain ⟨hi,he⟩ := roster_mem.mp hi
  obtain ⟨hj,hh⟩ := roster_mem.mp hj
  exact hi.apart hj fun h => hne (piece_eq h (by rw [he,h,hh]))

theorem free_iff (hi : i ∈ roster h F u) :
    e ∈ taken i ↔ e ∈ incident (zone i) ∧ e ∉ F := by
  rw [(roster_mem.mp hi).2,mem_sdiff]

theorem covers_seed (hh : 0 < h) (hu : ∀ e ∈ F, u e = 0) (he : (h:ℤ) < |u e|) :
    ∃ i ∈ roster h F u, e ∈ taken i := by
  have ht := seed hh he
  let P := component (area h u) (tail e)
  have hp : Island (area h u) P := island ht
  let i : Piece n := ⟨(P,incident P \ F),hp.chain,uses hp hu,sdiff_subset⟩
  refine ⟨i,roster_mem.mpr ⟨hp,rfl⟩,mem_sdiff.mpr
    ⟨incident_iff.mpr (.inl (self_mem ht)),?_⟩⟩
  intro h'
  rw [hu e h',abs_zero] at he
  omega

theorem piece_possible (hw : works m h F u) (hi : i ∈ roster h F u) :
    possible (zone i) (taken i) m u := by
  rw [(roster_mem.mp hi).2]
  exact hw.2 _ (roster_mem.mp hi).1

theorem updated_inside (hw : works m h F u) (hi : i ∈ roster h F u) (he : e ∈ taken i) :
    updated m h F u e = u e + grad n (fix (zone i) (taken i) m u) e := by
  rw [updated,Pi.add_apply,Finset.sum_apply,sum_eq_single_of_mem i hi]
  intro j hj hn
  exact (piece_possible hw hj).chosen.outside _ (fun h' =>
    disjoint_left.mp (roster_distinct hi hj hn.symm).edges (incident_sub _ he) (incident_sub _ h'))

theorem updated_outside (hw : works m h F u) (he : ∀ i ∈ roster h F u, e ∉ taken i) :
    updated m h F u e = u e := by
  rw [updated,Pi.add_apply,Finset.sum_apply,sum_eq_zero (fun i hi =>
    (piece_possible hw hi).chosen.outside e (he i hi)),add_zero]

end AH.Park
