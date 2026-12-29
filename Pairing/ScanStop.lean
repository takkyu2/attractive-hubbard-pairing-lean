module

public import Pairing.ScanNext
import Mathlib.Tactic.Linarith

/-! # Finite stopping, replay and existence of a small base -/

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

def scan (m h : ℕ) (F : Finset (Bond n)) (u : Field n) : ℕ → Finset (Bond n)
  | 0 => F
  | r+1 => scan m h F u r ∪ more m h F (scan m h F u r) u

def readSet (m h : ℕ) (F : Finset (Bond n)) (u : Field n) :=
  scan m h F u (Fintype.card (Bond n))

theorem scan_mono (m h : ℕ) (F : Finset (Bond n)) (u : Field n) :
    Monotone (scan m h F u) :=
  monotone_nat_of_le_succ fun i => by rw [scan]; exact subset_union_left

theorem read_frozen (m h : ℕ) (F : Finset (Bond n)) (u : Field n) : F ⊆ readSet m h F u :=
  scan_mono m h F u (Nat.zero_le _)

theorem scan_stop (m h : ℕ) (F : Finset (Bond n)) (u : Field n) (r : ℕ) :
    more m h F (scan m h F u r) u ⊆ scan m h F u r ∨ r < (scan m h F u (r+1)).card := by
  by_cases he : more m h F (scan m h F u r) u ⊆ scan m h F u r
  · exact .inl he
  have ht : scan m h F u r ⊂ scan m h F u (r+1) := by
    rw [scan]
    exact ⟨subset_union_left,fun hh => he (subset_union_right.trans hh)⟩
  refine .inr (lt_of_le_of_lt ?_ (card_lt_card ht))
  cases r with
  | zero => exact Nat.zero_le _
  | succ r =>
    rcases scan_stop m h F u r with hh|hh
    · rw [scan,union_eq_left.mpr hh] at he
      exact False.elim (he hh)
    exact hh
termination_by r

theorem read_base (hw : works m h F u) :
    ∃ v, shares (readSet m h F u) u v ∧ Base m h F (readSet m h F u) v := by
  apply finished hw
  exact (scan_stop m h F u _).resolve_right (not_lt.mpr (card_le_univ _))

theorem scan_replay (hs : shares (scan m h F u r) u v) :
    scan m h F u r = scan m h F v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have ht := hs.down (scan_mono m h F u (Nat.le_succ r))
    rw [scan,scan,ht.more_eq,ih ht]

theorem replay (hs : shares (readSet m h F u) u v) : readSet m h F u = readSet m h F v :=
  scan_replay hs

end AH.Park
