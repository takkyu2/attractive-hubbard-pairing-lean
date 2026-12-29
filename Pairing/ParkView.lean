module

public import Pairing.ParkRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A maximal bound on the unbounded input from every exterior site -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

def fromSet (P : Finset (Site n)) := univ.filter fun e : Bond n => tail e ∈ P

@[simp] theorem from_iff : e ∈ fromSet P ↔ tail e ∈ P := by
  rw [fromSet,mem_filter,and_iff_right (mem_univ _)]

theorem from_le (P : Finset (Site n)) : (fromSet P).card ≤ 4*P.card :=
  (card_le_card (show fromSet P ⊆ incident P from fun _ he =>
    incident_iff.mpr (Or.inl (from_iff.mp he)))).trans (incident_size P)

theorem from_weight (P : Finset (Site n)) (w : Bond n → ℕ) :
    ∑ e ∈ fromSet P, w e = ∑ e, part w P e := by
  rw [fromSet,sum_filter]
  rfl

theorem volume_bound (hh : 0 < h) (hx : x ∉ area h u) (r : ℕ) :
    ∑ e ∈ fromSet (disk x r), (u e).natAbs ≤
      h*((4*r+1)^2 + 4*(2*r+1)^2) := by
  calc
    _ ≤ ∑ e ∈ fromSet (disk x r), h*(weight h u e+1) :=
      sum_le_sum fun e _ => load_hi hh (u e)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,from_weight,sum_const,nsmul_eq_mul,mul_one]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (exterior hx r)
        ((from_le _).trans (Nat.mul_le_mul_left _ (disk_card ..))))

theorem volume_sq (hh : 0 < h) (hx : x ∉ area h u) (hr : 0 < r) :
    ∑ e ∈ fromSet (disk x r), (u e).natAbs ≤ 61*h*r^2 := by
  apply (volume_bound hh hx r).trans
  rw [mul_comm 61,mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith

end AH.Park
