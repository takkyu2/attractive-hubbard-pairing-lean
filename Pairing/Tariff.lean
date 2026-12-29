module

public import Pairing.Activity
public import Pairing.RareLetter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nonnegative rates for a marked electron history through a fixed window -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open GibbsTrace Records Wire

variable {X I J : Type} [Fintype X] [Fintype J] [AddCommGroup X] [Fintype I] (e : J ↪ X)
  (δ : I → X) (z w : Fock J) (a b u : ℝ)

def fee (p : J × Bool) : ℝ := if z = w ∧ accepts z p then u*a else 0

def price (l : ℝ) : Mark J → ℝ
  | none => if z = w then idle J a u else l*(u*b*moves e δ z w)
  | some p => l * fee z w a u p

variable {a b u}

theorem price_nn {l : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (p : Mark J) : 0 ≤ price e δ z w a b u l p := by
  cases p with
  | none =>
    rw [price]
    split
    · exact (Real.exp_pos _).le
    exact mul_nonneg hl (mul_nonneg (by positivity) (moves_nn ..))
  | some p => rw [price,fee]; split <;> positivity

theorem pin_bound (t U μ β : ℝ) (p : J × Bool) (ha : 0 ≤ β*U/2) (hu : 0 ≤ u) :
    Bound (select e z * visible e δ t U μ β u (some p) * select e w)
      (fee z w (β*U/2) u p) := by
  rw [visible_pin,Matrix.mul_smul,Matrix.smul_mul,allows,fee]
  by_cases hz : z = w
  · subst w
    by_cases hp : accepts z p
    · simp only [hp,ite_true,select_sq,and_self]
      simpa only [mul_one] using (select_bound e z).smul (mul_nonneg hu ha)
    simp [hp,Bound]
  by_cases hp : accepts z p <;> simp [hp,hz,select_ne e z w hz,Bound]

variable {δ} {t U μ β l : ℝ}

theorem priced_visible (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hl : 1 < l) :
    ∀ᶠ N in atTop, ∀ (m : ℕ) (z w : Fock J) (p : Mark J), N = m+m →
    Priced m (2*Z δ t U μ β) (price e δ z w (β*U/2) (β*t) (dt N) l p)
      (select e z * visible e δ t U μ β (dt N) p * select e w) := by
  have hz := Z_pos δ t U μ β
  filter_upwards [priced_held e hs t hμ hβ,rare (Fock X) (show 0 < 2*Z δ t U μ β by positivity) hl]
    with N hh hr m z w p hm
  have hu : 0 ≤ dt N := by unfold dt; positivity
  cases p with
  | none =>
    by_cases h : z = w
    · subst w
      rw [price,ite_eq_left rfl]
      exact hh z m hm
    rw [price,ite_eq_right h,changed _ _ _ _ _ _ _ _ _ h]
    apply hr m _ _ hm (mul_nonneg (by positivity) (moves_nn ..))
    rw [← mul_assoc (dt N) β t]
    exact (moves_bound e δ z w h).smul (by positivity)
  | some p =>
    rw [price]
    apply hr m _ _ hm _ (pin_bound e δ z w t U μ β p (by positivity) hu)
    unfold fee; split <;> positivity

end AH.Census
