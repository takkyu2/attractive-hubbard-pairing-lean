module

public import Pairing.ScanArea
import Mathlib.Tactic.Linarith

/-! # Charging the growth of each final component to previously unread bonds only -/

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

def visitedCount (D P : Finset (Site n)) (R : Finset (Bond n)) :=
  (P ∩ (D ∪ ends R)).card

theorem old_new (R S : Finset (Bond n)) : R ∪ S = R ∪ (S \ R) := by
  ext e
  simp only [mem_union,mem_sdiff]
  tauto

theorem visitedCount_le (D P : Finset (Site n)) (R S : Finset (Bond n)) :
    visitedCount D P (R ∪ S) ≤ visitedCount D P R + 2*(S \ R).card := by
  rw [old_new]
  unfold visitedCount
  rw [ends_union,← union_assoc]
  refine (card_le_card (show P ∩ (D ∪ ends R ∪ ends (S \ R)) ⊆
    P ∩ (D ∪ ends R) ∪ ends (S \ R) from ?_)).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (ends_size _) _))
  simp only [subset_iff,mem_inter,mem_union]
  tauto

theorem prev_le (D P : Finset (Site n)) (R : Finset (Bond n))
    (ha : ∀ x ∈ ends S, x ∈ P → x ∈ D) :
    visitedCount D P (R ∪ S) ≤ visitedCount D P R := by
  apply card_le_card
  intro z hz
  rw [ends_union,mem_inter,mem_union,mem_union] at hz
  exact mem_inter.mpr ⟨hz.1,mem_union.mpr (hz.2.elim .inl (fun h =>
    h.elim .inr (fun hs => .inl (ha z hs hz.1))))⟩

theorem step_cost (hw : works m h F u) (hh : 0 < h)
    (hs : stable (ends (R ∪ more m h F R u)) P) :
    visitedCount (guardSet h F u) P (R ∪ more m h F R u) ≤
      visitedCount (guardSet h F u) P R +
      4*∑ e ∈ more m h F R u \ R, part (weight h u) P e := by
  rcases more_cost hw R with ha|⟨W,hd,he⟩
  · exact (prev_le _ _ R (fun _ hz _ => ha hz)).trans (Nat.le_add_right ..)
  rw [he] at hs ⊢
  by_cases ha : ∃ x ∈ points W, x ∈ P
  · obtain ⟨x,hx,hy⟩ := ha
    have ht := (circuit_chain hd.loop).into (ends_mono subset_union_right) hs hx hy
    have hb : ∑ e ∈ foot W \ R, part (weight h u) P e =
        ∑ e ∈ foot W \ R, weight h u e :=
      sum_congr rfl fun e h' => ite_eq_left (ht (ends_tail (mem_sdiff.mp h').1))
    rw [hb]
    exact (visitedCount_le _ _ R (foot W)).trans (Nat.add_le_add_left (by
      have := hd.cost hh
      omega) _)
  exact (prev_le _ _ R (fun x hx hy => False.elim (ha ⟨x,hx,hy⟩))).trans (Nat.le_add_right ..)

end AH.Park
