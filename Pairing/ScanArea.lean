module

public import Pairing.ScanStop
import Mathlib.Tactic.Linarith

/-! # A deterministic envelope for all observations except negative cycles -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

def raw (h : ℕ) (F : Finset (Bond n)) (u : Field n) :=
  ends F ∪ area h u

def spread (D : Finset (Site n)) := cloud 2 (cloud 2 (cloud 2 D))

def guardSet (h : ℕ) (F : Finset (Bond n)) (u : Field n) := spread (raw h F u)

theorem sub_cloud (D : Finset (Site n)) : D ⊆ cloud 2 D :=
  fun _ hx => cloud_near hx (by simp)

theorem sub_spread (D : Finset (Site n)) : D ⊆ spread D :=
  (sub_cloud D).trans ((sub_cloud _).trans (sub_cloud _))

theorem guard_frozen (h : ℕ) (F : Finset (Bond n)) (u : Field n) :
    ends F ⊆ guardSet h F u :=
  subset_union_left.trans (sub_spread _)

theorem guard_area (h : ℕ) (F : Finset (Bond n)) (u : Field n) :
    area h u ⊆ guardSet h F u :=
  subset_union_right.trans (sub_spread _)

theorem shield_guard (h : ℕ) (F R : Finset (Bond n)) (u : Field n) :
    ends (shield h F (restrict R u)) ⊆ guardSet h F u := by
  have ha : ends (anchor h F (restrict R u)) ⊆ cloud 2 (raw h F u) := by
    rw [anchor,ends_union]
    exact union_subset (subset_union_left.trans (sub_cloud _))
      ((ends_near _).trans (cloud_mono ((restrict_area ..).trans subset_union_right)))
  rw [shield,ends_union]
  exact union_subset (ha.trans ((sub_cloud _).trans (sub_cloud _)))
    ((ends_near _).trans (cloud_mono (cloud_mono ha)))

theorem more_cost (hw : works m h F u) (R : Finset (Bond n)) :
    ends (more m h F R u) ⊆ guardSet h F u ∨
    ∃ W, Debt (2*h) R u W ∧ more m h F R u = foot W := by
  rcases more_cases m h F R u with ⟨_,he|he|he⟩|he
  · left; rw [he]; exact shield_guard ..
  · obtain ⟨x,e,hf,hn,he⟩ := he
    left
    rw [he]
    exact (hf.cost hw hn).trans ((cloud_mono subset_union_right).trans
      ((sub_cloud _).trans (sub_cloud _)))
  · exact .inr he
  left
  rw [he]
  simp [ends]

end AH.Park
