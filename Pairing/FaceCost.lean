module

public import Pairing.FaceWindow
public import Pairing.AdmissiblePath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the jumps required to disagree with a local projection -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

theorem tilt_count {c : ℝ} (hc : 0 ≤ c) (hk : 1 ≤ k) (z : State J n) :
    k^number S z ≤ boost S c k z := by
  rw [boost_eq]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by unfold integral dt; positivity))

set_option maxHeartbeats 480000 in
theorem on_paths (i : I) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hk : 1 ≤ k)
    (hcold : 2048*(Fintype.card I:ℝ)^2*k*t ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (a : Coord n) (S : Finset (Coord n)) (v : ℝ) (f : Tape n J → ℝ),
      N = side n → side n = m+m → live S a → 0 ≤ v → (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ z R, legal e δ S z R → duplex Q (z a) → f R ≤ v*k^number S z) →
      sample a δ t U μ β i e S Q f ≤ (2*Z δ t U μ β) *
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
  filter_upwards [slack_eventually J ha hb,window_bound e Q i hs ht hU hμ hβ
    (slack_gt ha hb) hε] with N hx h n m a S v f hn hm ha' hv hf₁ hf₂ hfg
  subst N
  refine (h n m a S f rfl hm ha' hf₁ hf₂).trans (add_le_add (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (Z_pos ..).le)) le_rfl)
  have hs := time_sum e S δ ha hb hc hx (zero_lt_one.trans_le hk) hr
  have he : clockCost k (duration S (β*scale t U)) (Fintype.card I) (Fintype.card J) =
      Real.exp (S.card*(dt (side n)*expense (β*U/2) (β*t) k (Fintype.card I) (Fintype.card J))) := by
    have hu := Real.exp_injective (change_units t U k (Fintype.card I) (Fintype.card J) hβ)
    rw [hu,clockCost,duration]
    congr 1; ring
  rw [tax,he]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hv)
  rw [tally,Finset.mul_sum]
  apply sum_le_sum
  intro z _
  apply le_trans _ (time_change e S δ z ha hb (slack_gt ha hb).le (slack_le hb hc)
    hx (zero_le_one.trans hk) (fun _ => v*boost S (β*U/2) k z) hv
      (by rw [← Finset.mul_sum,clocks_one _ _ ha.le,mul_one]))
  apply sum_le_sum
  intro R _
  have hn : 0 ≤ ∏ j, ticket e S δ (z (j-1)) (z j) (β*U/2) (β*t) (slack (β*U/2) (β*t))
      (dt (side n)) j (R j) := prod_nonneg fun _ _ => ticket_nn _ _ _ _ _ ha.le hb.le
        (zero_le_one.trans (slack_gt ha hb).le) (by unfold dt; positivity) _ _
  rcases hn.eq_or_lt with he|he
  · rw [← he,mul_zero,mul_zero]
  apply mul_le_mul_of_nonneg_right _ he.le
  split
  · refine (hfg z R (supported e δ S he.ne') ‹_›).trans (mul_le_mul_of_nonneg_left ?_ hv)
    exact tilt_count ha.le hk z
  exact mul_nonneg hv (boost_nn _ _ _ (zero_le_one.trans hk))

end AH.Census.Face
