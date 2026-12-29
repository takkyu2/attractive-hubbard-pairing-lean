module

public import Pairing.ParkQueue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One request per complete threshold unit only on exceptionally large bonds -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

def loads (h : ℕ) (t : ℤ) := if h < t.natAbs then t.natAbs / h else 0
def weight (h : ℕ) (u : Bond n → ℤ) (e : Bond n) := loads h (u e)

theorem abs_int (t : ℤ) : |t| = (t.natAbs:ℤ) := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]; omega
  rw [abs_of_nonpos h]; omega

theorem load_pos (hh : 0 < h) (t : ℤ) :
    0 < loads h t ↔ (h:ℤ) < |t| := by
  rw [abs_int]
  unfold loads
  split
  next ht => exact iff_of_true (Nat.div_pos ht.le hh) (by omega)
  next ht => omega

theorem load_le (h : ℕ) (t : ℤ) : h * loads h t ≤ t.natAbs := by
  rw [loads]
  split
  · exact Nat.mul_div_le ..
  simp

theorem load_hi (hh : 0 < h) (t : ℤ) : t.natAbs ≤ h*(loads h t + 1) := by
  rw [loads]
  split
  · rw [Nat.mul_add,Nat.mul_one]
    have hm := Nat.mod_add_div t.natAbs h
    have ht := Nat.mod_lt t.natAbs hh
    omega
  next ht => simpa using le_of_not_gt ht

theorem load_square (h : ℕ) (t : ℤ) : (h:ℝ)^2*loads h t ≤ (t:ℝ)^2 := by
  have he : (h:ℝ)*loads h t ≤ |(t:ℝ)| := by
    rw [← Int.cast_abs,abs_int]
    exact_mod_cast load_le h t
  have hs := sq_le_sq.mpr (show |(h:ℝ)*loads h t| ≤ |(t:ℝ)| by
    rwa [abs_of_nonneg (by positivity : 0 ≤ (h:ℝ)*loads h t)])
  apply le_trans _ hs
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact_mod_cast (show loads h t ≤ loads h t ^ 2 by
    generalize loads h t = k
    cases k <;> nlinarith)

def restrict (S : Finset (Bond n)) (u : Bond n → ℤ) (e : Bond n) :=
  if e ∈ S then u e else 0

def area (h : ℕ) (u : Bond n → ℤ) := patch (weight h u)

@[simp] theorem loads_zero (h : ℕ) : loads h 0 = 0 := by simp [loads]

theorem weight_restrict (S : Finset (Bond n)) (h : ℕ) (u : Bond n → ℤ) (e : Bond n) :
    weight h (restrict S u) e = if e ∈ S then weight h u e else 0 := by
  by_cases he : e ∈ S <;> simp [restrict,weight,he]

theorem energy_bill (S : Finset (Bond n)) (h : ℕ) (u : Bond n → ℤ) :
    (h:ℝ)^2 * (area h (restrict S u)).card ≤ ∑ e ∈ S, (u e:ℝ)^2 := by
  have hp := capacity (queue (weight h (restrict S u)))
  rw [length] at hp
  simp only [weight_restrict,← sum_filter,filter_mem_eq_inter,univ_inter] at hp
  have he : ((area h (restrict S u)).card:ℝ) ≤ (∑ e ∈ S, weight h u e : ℕ) :=
    Nat.cast_le.mpr hp
  apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [Nat.cast_sum,mul_sum]
  exact sum_le_sum fun e _ => load_square h (u e)

end AH.Park
