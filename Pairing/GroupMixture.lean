module

public import Pairing.GroupLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Sums of tests on compatible hidden histories -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census.Group
open Records

variable {J X I C Ω : Type} [Fintype C] [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  [Fintype Ω] (e : J ↪ X) (δ : I → X) {F : J → C} {M : ℕ}

theorem add_tests [Nonempty I] {n : ℕ} (S : Finset (Coord n)) {a b g : ℝ}
    (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (ha : 0 < a) (hb : 0 < b) (hc : b ≤ a)
    (hx : dt (side n)*a*Fintype.card J ≤ slack a b - 1) (he : g = gain a b (Fintype.card I) M)
    (k : Ω → Coord n → C → ℝ) (hk : ∀ ω i c, 0 < k ω i c)
    (f : Tape n J → ℝ) (A : Ω → State J n → Tape n J → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hfg : ∀ z R, legal e δ S z R → f R ≤ ∑ ω, A ω z R)
    (htest : ∀ ω z, ∑ R, A ω z R ^ 2 * clocks S a z R ≤ (v * test F S a g (k ω) z)^2) :
    census e S δ a b (slack a b) f ≤ v * ∑ ω, totalCost (I := I) F S (k ω) M (b^2/a) := by
  have hg : 0 < g := by rw [he,gain]; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun ω _ => tilted_sum e δ S hF hw hm ha hb hc hx (hk ω) he)) hv)
  rw [census,sum_comm (f := fun ω (z : State J n) => ∏ i, edge e δ F S a b g
    (k ω) i (z (i-1)) (z i)),Finset.mul_sum]
  apply sum_le_sum
  intro z _
  rw [Finset.mul_sum]
  apply le_trans _ (sum_le_sum fun ω _ =>
    local_change e δ S z ha hb hc hx hg (hk ω) (A ω z) hv (htest ω z))
  rw [sum_comm (f := fun ω R => A ω z R * _)]
  apply sum_le_sum
  intro R _
  rw [← Finset.sum_mul]
  have hn : 0 ≤ ∏ j, ticket e S δ (z (j-1)) (z j) a b (slack a b)
      (dt (side n)) j (R j) := prod_nonneg fun _ _ => ticket_nn _ _ _ _ _ ha.le hb.le
        (zero_le_one.trans (slack_gt ha hb).le) (by unfold dt; positivity) _ _
  rcases hn.eq_or_lt with hz|hz
  · rw [← hz,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (hfg z R (supported e δ S hz.ne')) hz.le

variable (i : I) {δ} {t U μ β ε : ℝ}

theorem mixture (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (v : ℝ) (f : Tape n J → ℝ)
      (A : Ω → State J n → Tape n J → ℝ) (k : Ω → Coord n → C → ℝ),
      N = side n → side n = m+m → 0 ≤ v → (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ ω i c, 0 < k ω i c) → (∀ z R, legal e δ S z R → f R ≤ ∑ ω, A ω z R) →
      (∀ ω z, ∑ R, A ω z R ^ 2 * clocks S (β*U/2) z R ≤
        (v * test F S (β*U/2) (premium t U (Fintype.card I) M) (k ω) z)^2) →
      sample e S δ t U μ β i f ≤ (2*Z δ t U μ β) *
        (v * ∑ ω, totalCost (I := I) F S (k ω) M (β*scale t U)) + ε := by
  let _ : Nonempty I := ⟨i⟩
  have ha : 0 < β*U/2 := by positivity
  have hb : 0 < β*t := by positivity
  have hc : β*t ≤ β*U/2 := by linarith only [mul_le_mul_of_nonneg_left hcold hβ.le]
  have hg : premium t U (Fintype.card I) M = gain (β*U/2) (β*t) (Fintype.card I) M := by
    unfold gain premium; field_simp; norm_num
  have he : β*scale t U = (β*t)^2/(β*U/2) := by unfold scale; field_simp
  filter_upwards [slack_eventually J ha hb,window_bound e i hs ht hU hμ hβ
    (slack_gt ha hb) hε] with N hx h n m S v f A k hn heq hv hf₁ hf₂ hk hl htest
  subst N
  rw [he]
  exact (h n m S f rfl heq hf₁ hf₂).trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_tests e δ S hF hw hm ha hb hc hx hg k hk f A hv hl htest)
    (mul_nonneg (by norm_num) (Z_pos ..).le)) le_rfl)

end AH.Census.Group
