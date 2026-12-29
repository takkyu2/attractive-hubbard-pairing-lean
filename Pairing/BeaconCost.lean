module

public import Pairing.ConeMin
public import Pairing.Trigger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Price of simultaneously crossing the nominated thresholds -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon

def toll (b : ℝ) (l : ℕ) := 1 / b^(7+14*l)

variable {b : ℝ} {k : ℕ}

theorem price_link (hb : 1024 ≤ b) (l : ℕ) :
    32 * fall b l ≤ toll b l * budget b l := by
  have h₀ : 0 < b := by linarith
  have ht : 0 < toll b l := by unfold toll; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rate_lower (by linarith : 256 ≤ b) l) (by positivity : 0 ≤ b^40)) ht.le)
  unfold fall toll
  rw [← pow_mul,pow_add]
  calc
    _ ≤ b * (b^32 / b^(16*l)) :=
      mul_le_mul_of_nonneg_right (by linarith : 32 ≤ b) (by positivity)
    _ = _ := by
      rw [show b^(16*l) = b^(14*l) * b^(2*l) by rw [←pow_add,show 14*l+2*l=16*l by omega]]
      field_simp

theorem price_all (hb : 1024 ≤ b) (f : Fin k → ℕ) {A Z ε : ℝ} (hZ : 0 ≤ Z) :
    A * (∏ j, budget b (f j)) ≤ 2*Z * 32^k * (∏ j, fall b (f j)) +
      ε * (∏ j, budget b (f j)) →
      A ≤ 2*Z * (∏ j, toll b (f j)) + ε := by
  have hp : 0 < b := by linarith
  have he : 32^k * (∏ j, fall b (f j)) ≤ (∏ j, toll b (f j)) * ∏ j, budget b (f j) := by
    have h := prod_le_prod₀ (s := univ) (fun j _ => by unfold fall; positivity)
      (fun j _ => price_link hb (f j))
    rw [Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib] at h
    exact h
  intro h
  apply le_of_mul_le_mul_right _ (prod_pos (s := univ) (fun j _ => budget_pos hp (f j)))
  rw [add_mul,mul_assoc (2*Z)]
  rw [mul_assoc (2*Z)] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl)

end AH.Sweep.Beacon
