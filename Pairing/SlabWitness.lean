module

public import Pairing.WindowComparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A test need only dominate the observable on compatible occupation histories -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census
open Records

variable {J X I : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (δ : I → X) {n : ℕ} (S : Finset (Coord n))

def legal (z : State J n) (R : Tape n J) :=
  ∀ i ∈ S,
    (z (i-1) = z i ∨ ∃ (s : Bool) (a : Arc X I),
      agrees e (z (i-1)) (z i) s (dst δ a) (src δ a)) ∧
    (∀ p, R i = some p → z (i-1) = z i ∧ accepts (z i) p)

theorem supported {a b l u : ℝ} {z : State J n} {R : Tape n J}
    (h : ∏ i, ticket e S δ (z (i-1)) (z i) a b l u i (R i) ≠ 0) : legal e δ S z R := by
  intro i hi
  have hk := prod_ne_zero_iff.mp h i (mem_univ i)
  rw [ticket,ite_eq_left hi] at hk
  cases he : R i with
  | none =>
    refine ⟨?_,by simp⟩
    by_contra! hh
    have hv : moves e δ (z (i-1)) (z i) = 0 := by
      simp [moves,allowed,hh.2]
    simp [he,price,hh.1,hv] at hk
  | some p =>
    have hv : z (i-1) = z i ∧ accepts (z (i-1)) p := by
      by_contra ht
      simp [he,price,fee,ht] at hk
    exact ⟨Or.inl hv.1,fun q hq => by cases hq; exact ⟨hv.1,hv.1 ▸ hv.2⟩⟩

variable (i : I) {δ} {t U μ β k ε : ℝ}

theorem on_paths (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hk : 1 ≤ k)
    (hcold : 2048*(Fintype.card I:ℝ)^2*k*t ≤ U) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (v : ℝ) (f : Tape n J → ℝ) (g : State J n → Tape n J → ℝ),
      N = side n → side n = m+m → 0 ≤ v → (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ z R, legal e δ S z R → f R ≤ g z R) →
      (∀ z, ∑ R, g z R ^ 2 * clocks S (β*U/2) z R ≤ (v * boost S (β*U/2) k z)^2) →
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
    (slack_gt ha hb) hε] with N hx h n m S v f g hn hm hv hf₁ hf₂ hfg htest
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
  apply sum_le_sum
  intro z _
  apply le_trans _ (time_change e S δ z ha hb (slack_gt ha hb).le (slack_le hb hc)
    hx (zero_le_one.trans hk) (g z) hv (htest z))
  apply sum_le_sum
  intro R _
  have hn : 0 ≤ ∏ j, ticket e S δ (z (j-1)) (z j) (β*U/2) (β*t) (slack (β*U/2) (β*t))
      (dt (side n)) j (R j) := prod_nonneg fun _ _ => ticket_nn _ _ _ _ _ ha.le hb.le
        (zero_le_one.trans (slack_gt ha hb).le) (by unfold dt; positivity) _ _
  rcases hn.eq_or_lt with he|he
  · rw [← he,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (hfg z R (supported e δ S he.ne')) he.le

end AH.Census
