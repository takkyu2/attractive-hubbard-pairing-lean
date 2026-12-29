module

public import Pairing.Response
public import Pairing.Hop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# An exchange-scale upper bound for the equilibrium response
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
variable (δ : I → X) {t U μ β : ℝ} {i : I} {L : ℕ}

theorem avg_ev (t U μ β : ℝ) (B : Op X) :
    avg δ t U μ β B = ev (H δ t U μ) β B := by rw [ev_eq]; rfl

theorem hop_cap (ht : 0 ≤ t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (s : Bool) {x y : X} (h : x ≠ y) :
    |avg δ t U μ β (hop s x y)| ≤ 2 * defectRadius (Fintype.card I) t U β := by
  rw [avg_ev, ← electric_one]
  exact hop_thermal δ ht hU hμ hβ (fun _ => rfl) (by intro; norm_num) s h

theorem dia_sum (t U μ β : ℝ) (i : I) :
    avg δ t U μ β (dia δ t i) =
      2*t*((∑ x, avg δ t U μ β (hop false (x + δ i) x)) +
        (∑ x, avg δ t U μ β (hop true (x + δ i) x))) := by
  rw [dia, avg_add, avg_add, avg_add, avg_t, avg_t]
  simp only [forward,avg_smul,avg_sum]
  ring

theorem response_cap (hL : 0 < L) (hi : δ i ≠ 0) (ht : 0 ≤ t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (p : Bool) :
    response δ t U μ β i p L ≤ 2*t*defectRadius (Fintype.card I) t U β := by
  have h (s : Bool) : (∑ x, avg δ t U μ β (hop s (x + δ i) x)) ≤
      Fintype.card X * (2 * defectRadius (Fintype.card I) t U β) := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum (s := univ)
      (fun x _ => le_trans (le_abs_self _) (hop_cap δ ht hU hμ hβ s
        (show x + δ i ≠ x by simpa using hi)))
  apply (diamagnetic δ t U μ β i p hL hβ).trans
  rw [dia_sum, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (h false) (h true)) (by positivity : 0 ≤ 2*t)).trans_eq
    (by ring)

theorem stiffness_exchange (hL : 0 < L) (hi : δ i ≠ 0) (ht : 0 ≤ t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (htu : t ≤ U) (hb : 1 ≤ β * scale t U) :
    stiffness δ t U μ β i L ≤ (32 + 192 * Fintype.card I) * scale t U := by
  apply (response_cap δ hL hi ht hU hμ hβ false).trans
  apply le_of_mul_le_mul_left _ hβ
  have h : t/U ≤ β * scale t U := (div_le_one hU).mpr htu |>.trans hb
  have e := radius_cost (Fintype.card I) ht hU hβ
  rw [mul_div_assoc] at e
  linarith only [h,e]

end AH
