module

public import Pairing.ScanBill
import Mathlib.Tactic.Linarith

/-! # Counting every marked and every allocated site only once -/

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

theorem scan_cost (hw : works m h F u) (hh : 0 < h)
    (hs : stable (ends (scan m h F u r)) P) :
    visitedCount (guardSet h F u) P (scan m h F u r) ≤
      (P ∩ guardSet h F u).card + 4*∑ e ∈ scan m h F u r, part (weight h u) P e := by
  induction r with
  | zero =>
    rw [scan,visitedCount,union_eq_left.mpr (guard_frozen ..)]
    exact Nat.le_add_right ..
  | succ r ih =>
    let R := scan m h F u r
    let S := more m h F R u
    rw [scan] at hs ⊢
    have hi := ih (hs.down (ends_mono subset_union_left))
    apply (step_cost hw hh hs).trans
    have ha : (∑ e ∈ R ∪ S, part (weight h u) P e) =
        (∑ e ∈ R, part (weight h u) P e) + ∑ e ∈ S \ R, part (weight h u) P e := by
      rw [old_new,sum_union (disjoint_left.mpr (fun _ he he' => (mem_sdiff.mp he').2 he))]
    rw [ha,mul_add,← add_assoc]
    exact Nat.add_le_add_right hi _

theorem part_cost (hs : stable (area h u) P) (hn : area h u ≠ univ)
    (F : Finset (Bond n)) :
    ∑ e, part (weight h u) P e ≤ (P ∩ guardSet h F u).card := by
  have ha := part_eq (w := weight h u) hs
  have hb : patch (part (weight h u) P) ≠ univ := by
    rw [ha]
    exact fun he => hn (Subset.antisymm (subset_univ _) (he ▸ inter_subset_left))
  rw [← patch_exact hb,ha]
  exact card_le_card fun z hz =>
    mem_inter.mpr ⟨(mem_inter.mp hz).2,guard_area _ _ _ (mem_inter.mp hz).1⟩

end AH.Park
