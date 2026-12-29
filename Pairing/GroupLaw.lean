module

public import Pairing.GroupSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditional clock moment bound on separated subregions, in the full electron law -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census.Group
open Records

def premium (t U d M : ℝ) := U/(256*d*M*t)

variable {J X I C : Type} [Fintype C] [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (i : I) {δ : I → X} {t U μ β ε : ℝ} {F : J → C} {M : ℕ}

theorem law (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (v : ℝ) (f : Tape n J → ℝ)
      (A : State J n → Tape n J → ℝ) (k : Coord n → C → ℝ),
      N = side n → side n = m+m → 0 ≤ v → (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ i c, 0 < k i c) → (∀ z R, legal e δ S z R → f R ≤ A z R) →
      (∀ z, ∑ R, A z R ^ 2 * clocks S (β*U/2) z R ≤
        (v * test F S (β*U/2) (premium t U (Fintype.card I) M) k z)^2) →
      sample e S δ t U μ β i f ≤ (2*Z δ t U μ β) *
        (v * totalCost (I := I) F S k M (β*scale t U)) + ε := by
  let _ : Nonempty I := ⟨i⟩
  have ha : 0 < β*U/2 := by positivity
  have hb : 0 < β*t := by positivity
  have hc : β*t ≤ β*U/2 := by linarith only [mul_le_mul_of_nonneg_left hcold hβ.le]
  have hg : premium t U (Fintype.card I) M = gain (β*U/2) (β*t) (Fintype.card I) M := by
    unfold gain premium; field_simp; ring
  have he : β*scale t U = (β*t)^2/(β*U/2) := by unfold scale; field_simp
  filter_upwards [slack_eventually J ha hb,window_bound e i hs ht hU hμ hβ
    (slack_gt ha hb) hε] with N hx h n m S v f A k hn hm hv hf₁ hf₂ hk hl htest
  subst N
  rw [he]
  exact (h n m S f rfl hm hf₁ hf₂).trans (add_le_add (mul_le_mul_of_nonneg_left
    (local_count e δ S hF hw ‹0 < M› ha hb hc hx hk hg f A hv hl htest)
    (mul_nonneg (by norm_num) (Z_pos ..).le)) le_rfl)

end AH.Census.Group
