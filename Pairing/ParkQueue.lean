module

public import Pairing.ParkCut
public import Pairing.ParkSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Aggregating packets in a fixed global order of oriented bonds -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {w w' : Bond n → ℕ}

def queue (w : Bond n → ℕ) :=
  (univ : Finset (Bond n)).toList.flatMap fun e => List.replicate (w e) (tail e)

def patch (w : Bond n → ℕ) := fill (queue w)
def part (w : Bond n → ℕ) (P : Finset (Site n)) (e : Bond n) :=
  if tail e ∈ P then w e else 0

theorem subqueue (h : ∀ e, w e ≤ w' e) : (queue w).Sublist (queue w') := by
  unfold queue
  induction (univ : Finset (Bond n)).toList with
  | nil => simp
  | cons e L ih =>
    simp only [List.flatMap_cons]
    refine List.Sublist.append ?_ ih
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (h e)
    rw [hj,List.replicate_add]
    exact List.sublist_append_left ..

theorem patch_mono (h : ∀ e, w e ≤ w' e) : patch w ⊆ patch w' := fill_mono (subqueue h)

theorem request_mem : z ∈ queue w ↔ ∃ e, 0 < w e ∧ tail e = z := by
  simp only [queue,List.mem_flatMap,Finset.mem_toList,mem_univ,true_and,List.mem_replicate]
  simp [Nat.pos_iff_ne_zero,eq_comm]

theorem length (w : Bond n → ℕ) : (queue w).length = ∑ e, w e := by
  simp [queue,List.length_flatMap]

theorem queue_cut (w : Bond n → ℕ) (P : Finset (Site n)) :
    queue (part w P) = (queue w).filter fun z => decide (z ∈ P) := by
  unfold queue
  induction (univ : Finset (Bond n)).toList with
  | nil => rfl
  | cons e L ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.filter_append,ih]
    by_cases h : tail e ∈ P <;> simp [part,h]

theorem part_eq (hp : stable (patch w) P) : patch (part w P) = patch w ∩ P := by
  rw [patch,queue_cut,hp.sublist]
  rfl

theorem exterior (hx : x ∉ patch w) (r : ℕ) :
    ∑ e, part w (disk x r) e ≤ (4*r+1)^2 := by
  rw [← length,queue_cut]
  refine outside (fun h => hx (fill_mono (List.filter_sublist ..) h)) ?_
  intro z hz
  exact mem_disk.mp (of_decide_eq_true (List.mem_filter.mp hz).2)

end AH.Park
