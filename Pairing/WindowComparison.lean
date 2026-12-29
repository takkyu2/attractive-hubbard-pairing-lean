module

public import Pairing.SlabProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison on arbitrary time windows, uniformly on the whole low-temperature half-line -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open Records

variable {J X I : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (i : I) {δ : I → X} {t U μ β k ε : ℝ} {n : ℕ}

def duration (S : Finset (Coord n)) (τ : ℝ) := S.card * dt (side n) * τ

def tax (S : Finset (Coord n)) (J : Type) [Fintype J] (k τ d : ℝ) :=
  (Fintype.card (Fock J):ℝ) *
    (clockCost k (duration S τ) d (Fintype.card J) *
      (4*(Fintype.card (Fock J):ℝ))^(border S).card)

theorem comparison_windows (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hk : 1 ≤ k)
    (hcold : 2048*(Fintype.card I:ℝ)^2*k*t ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (v : ℝ) (f : Tape n J → ℝ),
      N = side n → side n = m+m → 0 ≤ v → (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ z, ∑ R, f R ^ 2 * clocks S (β*U/2) z R ≤ (v * boost S (β*U/2) k z)^2) →
      sample e S δ t U μ β i f ≤ (2*Z δ t U μ β) *
        (v * tax S J k (β*scale t U) (Fintype.card I)) + ε := by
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
  filter_upwards [slack_eventually J ha hb,window_bound e i hs ht hU hμ hβ
    (slack_gt ha hb) hε] with N hx h n m S v f hn hm hv hf₁ hf₂ htest
  subst N
  refine (h n m S f rfl hm hf₁ hf₂).trans (add_le_add (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (Z_pos ..).le)) le_rfl)
  have hs := time_sum e S δ ha hb hc hx (zero_lt_one.trans_le hk) hr
  have he : clockCost k (duration S (β*scale t U)) (Fintype.card I) (Fintype.card J) =
      Real.exp (S.card*(dt (side n)*expense (β*U/2) (β*t) k (Fintype.card I) (Fintype.card J))) := by
    have hu := Real.exp_injective (change_units t U k (Fintype.card I) (Fintype.card J) hβ)
    rw [hu,clockCost,duration]
    congr 1; ring
  rw [tax,he]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hv)
  rw [census,Finset.mul_sum]
  exact sum_le_sum (fun z _ => time_change e S δ z ha hb (slack_gt ha hb).le (slack_le hb hc)
    hx (zero_le_one.trans hk) f hv (htest z))

end AH.Census
