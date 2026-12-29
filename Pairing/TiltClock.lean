module

public import Pairing.ClockBill
public import Pairing.SquareCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential tilts of the number of jumps and integrated unmatched occupation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Records

variable {J X I : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (δ : I → X) (z w : Fock J) (a b l u k : ℝ) {n : ℕ}

def tilt := Real.exp (u*a*(odd z).card/4) * if z = w then 1 else k

def cost := Real.exp (u*a*(odd z).card/4) * bill e δ z w a (k*b) l u

def premium (z : State J n) := ∏ i, tilt (z (i-1)) (z i) a (dt (side n)) k

def jumps (z : State J n) := univ.filter fun i => z (i-1) ≠ z i

def timeOdd (z : State J n) : ℝ := ∑ i, dt (side n) * (odd (z (i-1))).card

theorem premium_eq (z : State J n) :
    premium a k z = Real.exp (a/4 * timeOdd z) * k^(jumps z).card := by
  have he (i : Coord n) : (if z (i-1) = z i then (1:ℝ) else k) =
      if z (i-1) ≠ z i then k else 1 := by split <;> simp [*]
  simp only [premium,tilt,he,prod_mul_distrib,← Real.exp_sum,← prod_filter,prod_const,jumps]
  rw [timeOdd,Finset.mul_sum]
  congr 2
  exact sum_congr rfl fun i _ => by ring

variable {a b l u k}

theorem tilt_nn (a u : ℝ) (hk : 0 ≤ k) : 0 ≤ tilt z w a u k := by
  unfold tilt; split <;> positivity

theorem cost_tilt (a b l u k : ℝ) :
    cost e δ z w a b l u k = tilt z w a u k * bill e δ z w a b l u := by
  rw [cost,tilt,mul_assoc]
  by_cases h : z = w
  · subst w
    have he : moves e δ z z = 0 := by simp [moves,allowed]
    simp [bill,he]
  simp only [bill,h,ite_false,zero_add]
  ring

theorem cost_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hx : u*a*Fintype.card J ≤ l-1) (hk : 0 ≤ k) : 0 ≤ cost e δ z w a b l u k := by
  rw [cost_tilt]
  exact mul_nonneg (tilt_nn _ _ _ _ hk) (bill_nn _ _ _ _ ha hb hu hl hl' hx)

theorem tilted (z : State J n) (ha : 0 < a) (hb : 0 ≤ b) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hx : dt (side n)*a*Fintype.card J ≤ l-1) (hk : 0 ≤ k)
    (f : Tape n J → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hf : ∑ R, f R ^ 2 * watch z a R ≤ (v * premium a k z)^2) :
    ∑ R, f R * law e δ a b l z R ≤
      v * ∏ i, cost e δ (z (i-1)) (z i) a b l (dt (side n)) k := by
  have hu : 0 < dt (side n) := by unfold dt side; positivity
  have hp : 0 ≤ premium a k z := prod_nonneg fun _ _ => tilt_nn _ _ _ _ hk
  simp only [cost_tilt,prod_mul_distrib,← mul_assoc]
  exact square_product (fun i => tick (z (i-1)) a (dt (side n)))
    (fun i => price e δ (z (i-1)) (z i) a b (dt (side n)) l)
    (fun i => bill e δ (z (i-1)) (z i) a b l (dt (side n)))
    (fun i => tick_nn _ ha.le hu.le)
    (fun i => price_ac _ e δ _ b l ha hu)
    (fun i => bill_bound e δ _ _ b ha hu hl hl' hx)
    (fun i => bill_nn e δ _ _ ha.le hb hu.le hl hl' hx) f (mul_nonneg hv hp) hf

end AH.Census
