module

public import Pairing.ClockSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Direct comparison of the physical record law to independent local clocks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open Records

variable {J X I : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (i : I) {δ : I → X} {t U μ β k ε : ℝ}

theorem slack_eventually (J : Type) [Fintype J] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ N in atTop, dt N*a*Fintype.card J ≤ slack a b-1 := by
  have he := (Wire.dt_zero.mul_const a).mul_const (Fintype.card J:ℝ)
  simp only [zero_mul] at he
  exact he.eventually (ge_mem_nhds (sub_pos.mpr (slack_gt ha hb)))

def clockCost (k τ d j : ℝ) := Real.exp ((4+32768*d^3*k^2) * j * τ)

theorem change_units (t U k d j : ℝ) (hβ : 0 < β) :
    Real.exp (expense (β*U/2) (β*t) k d j) = clockCost k (β*scale t U) d j := by
  have he : (β*t)^2 / (β*U/2) = β*scale t U := by
    unfold scale
    by_cases hU : U = 0
    · simp [hU]
    field_simp
  rw [expense,he,clockCost]

theorem comparison_exchange (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hk : 1 ≤ k)
    (hcold : 2048*(Fintype.card I:ℝ)^2*k*t ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (v : ℝ) (f : Tape n J → ℝ), N = side n → side n = m+m →
      0 ≤ v → (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ z, ∑ R, f R ^ 2 * watch z (β*U/2) R ≤ (v * premium (β*U/2) k z)^2) →
      measured e δ t U μ β i f ≤ (2*Z δ t U μ β) * (v * (Fintype.card (Fock J) *
        clockCost k (β*scale t U) (Fintype.card I) (Fintype.card J))) + ε := by
  let _ : Nonempty I := ⟨i⟩
  have ha : 0 < β*U/2 := by positivity
  have hb : 0 < β*t := by positivity
  have hd : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hf := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hd) hk
  have hc : β*t ≤ β*U/2 := by
    have h : 2*t ≤ U := by nlinarith only [hcold,ht,mul_le_mul_of_nonneg_right hf ht.le]
    linarith only [mul_le_mul_of_nonneg_left h hβ.le]
  have hr : ratio (β*U/2) (β*t) k (Fintype.card I) ≤ 1 := by
    apply (div_le_one ha).mpr
    linarith only [mul_le_mul_of_nonneg_left hcold hβ.le]
  filter_upwards [slack_eventually J ha hb,domination e i hs ht hU hμ hβ
    (slack_gt ha hb) hε] with N hx h n m v f hn hm hv hf₁ hf₂ htest
  subst N
  refine (h n m f rfl hm hf₁ hf₂).trans (add_le_add (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (Z_pos ..).le)) le_rfl)
  rw [← change_units _ _ _ _ _ hβ]
  exact major_test e δ ha hb hc hx (zero_lt_one.trans_le hk) hr f hv htest

end AH.Census
