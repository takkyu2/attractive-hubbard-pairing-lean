module

public import Pairing.Midpoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # A gauge ramp word is controlled by its two endpoints -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace
namespace AH.TimeGauge
open Board

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

theorem dyadic {f : ℕ → ℝ} {r : ℝ}
    (hm : ∀ i k : ℕ, f (i+k) ≤ max (f i) (f (i+(k+k)))) (m i j : ℕ)
    (hi : f i ≤ r) (he : f (i+2^m) ≤ r) (hj : i ≤ j) (hj' : j ≤ i+2^m) : f j ≤ r := by
  induction m generalizing i with
  | zero =>
    rcases (show j = i ∨ j = i+2^0 by norm_num at hj' ⊢; omega) with hj|hj
    · rwa [hj]
    rwa [hj]
  | succ m ih =>
    rw [pow_succ,mul_two] at he hj'
    have hb := (hm i (2^m)).trans (max_le hi he)
    rcases le_total j (i+2^m) with h|h
    · exact ih i hi hb hj h
    exact ih (i+2^m) hb (by rwa [Nat.add_assoc]) h (by rwa [Nat.add_assoc])

theorem no_gauge (A : M) : gauge 0 A = A := by
  ext i j; simp [gauge_apply]

theorem ramp {n : ℕ} (hn : 0 < n) (A : M) (v : ι → ℝ) (m j : ℕ) (hj : j ≤ 2^m) :
    moment n (gauge (j • v) A) ≤ max (moment n A) (moment n (gauge ((2^m:ℕ) • v) A)) := by
  let f := fun k : ℕ => moment n (gauge (k • v) A)
  apply dyadic (f := f) _ m 0 j _ _ (Nat.zero_le _) (by simpa using hj)
  · intro i k
    have he := middle hn A ((i+k) • v) (-(k • v))
    rw [neg_neg,add_smul,show -(k • v)+(i • v+k • v) = i • v by abel,
      show k • v+(i • v+k • v) = (i+(k+k)) • v by rw [add_smul,add_smul]; abel] at he
    rw [← add_smul] at he
    exact he
  · simpa only [f,zero_smul,no_gauge] using
      (le_max_left (moment n A) (moment n (gauge ((2^m:ℕ) • v) A)))
  simp only [f,zero_add]
  exact le_max_right ..

def weight (v : ι → ℝ) : M := (gaugeUnit v).val

theorem weight_eq (v : ι → ℝ) : weight v = exp (diagonal v) := by
  rw [Matrix.exp_diagonal]
  simp [weight,gaugeUnit,Real.exp_eq_exp_ℝ]

theorem weight_add (v w : ι → ℝ) : weight (v+w) = weight v * weight w := by
  unfold weight gaugeUnit
  simp [diagonal_mul_diagonal,Real.exp_add]

theorem telescope (v : ι → ℝ) (A : M) (k : ℕ) :
    weight ((k+1) • v) * A^(k+1) =
      gauge (k • v) (weight v*A) * (weight (k • v)*A^k) := by
  have he (w : ι → ℝ) (B : M) : gauge w B * weight w = weight w * B := by
    rw [gauge,weight,mul_assoc,(gaugeUnit w).inv_val,mul_one]
  rw [← mul_assoc,he,← mul_assoc,← weight_add,add_smul,one_smul,pow_succ']
  simp only [mul_assoc]

theorem climb {s : Finset M} (v : ι → ℝ) (A : M) (k : ℕ)
    (hs : ∀ i : ℕ, i < k → gauge (i • v) (weight v*A) ∈ s) :
    weight (k • v)*A^k ∈ words s k := by
  induction k with
  | zero =>
    rw [zero_smul,pow_zero,mul_one,weight_eq,show diagonal (0:ι → ℝ) = 0 from diagonal_zero,exp_zero]; exact Board.zero
  | succ k ih =>
    rw [telescope]
    exact Board.succ.mpr ⟨_,hs k (by omega),_,ih (fun i hi => hs i (by omega)),rfl⟩

end AH.TimeGauge
