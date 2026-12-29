module

public import Pairing.RiseLip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform slope bound outside the final occupied set -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

structure Perturbs (h : ℕ) (u : Field n) (g : Height n) : Prop where
  bound : ∀ e, (grad n g e).natAbs ≤ (u e).natAbs + 12*h

theorem combine (hh : 0 < h) {p : Field n} (hp : ∀ e, (p e).natAbs ≤ 10)
    (hv : ∀ e, grad n g e = 0 ∨ (v e).natAbs ≤ 2*h) :
    Perturbs h (v+p+grad n g) g := by
  constructor
  intro e
  have ht := hp e
  simp only [Pi.add_apply]
  rcases hv e with he|he
  · rw [he]; simp
  omega

theorem Perturbs.growth (hh : 0 < h) (ht : Perturbs h u g) (hx : x ∉ area h u) :
    budget (500*h) g x := by
  intro r hr
  refine (sum_le_sum fun e _ => ht.bound e).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  have hc := (from_le _).trans (Nat.mul_le_mul_left 4 (disk_card x r))
  have hd : 4*(2*r+1)^2 ≤ 36*r^2 := by nlinarith
  have hf := Nat.mul_le_mul_right (12*h) (hc.trans hd)
  exact (Nat.add_le_add (volume_sq hh hx hr) hf).trans (by nlinarith [Nat.zero_le (h*r^2)])

theorem Perturbs.slope (hh : 0 < h) (ht : Perturbs h u g)
    (hx : x ∉ area h u) (hy : y ∉ area h u) :
    (g x-g y).natAbs ≤ 112000*h*dist x y := by
  apply (lipschitz (ht.growth hh hx) (ht.growth hh hy)).trans_eq
  ring

end AH.Park
