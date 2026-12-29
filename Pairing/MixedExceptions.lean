module

public import Pairing.GroupCost
public import Pairing.SectorTrial
public import Pairing.GroupMixture
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Independent tests of the clocks together with the hidden jump penalties -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census.Group
open Records

variable {J X I C B : Type} [Fintype C] [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  [Fintype B] [Nonempty B] (e : J ↪ X) (i : I) {δ : I → X}
  {t U μ β ε : ℝ} {F : J → C} {M : ℕ}

theorem scaled_bound {D : Type} [Fintype D] (f g : D → ℝ) (v b : ℝ)
    (h : ∑ d, f d ^ 2 * g d ≤ 2) :
    ∑ d, (f d * (v*b))^2 * g d ≤ (2*v*b)^2 := by
  simp only [mul_pow (f _),mul_right_comm _ ((v*b)^2),← Finset.sum_mul]
  rw [mul_assoc (2:ℝ) v b,mul_pow (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (h.trans (by norm_num : (2:ℝ) ≤ 2^2)) (sq_nonneg (v*b))

theorem mixed_exceptions (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (r D : ℝ) (f : Tape n J → ℝ)
      (K : C → B → Coord n → ℝ) (L : State J n → C → Tape n J → ℝ),
      N = side n → side n = m+m → 0 < r → (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ c b i, 0 < K c b i) → duration S (β*scale t U) ≤ D →
      (∀ c b, power S (β*scale t U) (K c b) ≤ D) →
      (∀ z c R, 0 ≤ L z c R) →
      (∀ z c, ∑ Y, L z c Y ^ 2 * trialLaw F c S z (dt N * (β*U/2)) Y ≤ 1) →
      (∀ z R, legal e δ S z R → 0 < f R → ∀ c, r * Fintype.card B ≤
        L z c (recordOf F R c) * ∑ b, portion F c S (β*U/2) (premium t U (Fintype.card I) M) z (K c b)) →
      sample e S δ t U μ β i f ≤ (2*Z δ t U μ β) *
        (2*(r⁻¹)^Fintype.card C * ceilingCost S D (Fintype.card I) M J) + ε := by
  let _ : Nonempty I := ⟨i⟩
  have hg : 0 < premium t U (Fintype.card I) M := by unfold premium; positivity
  filter_upwards [mixture (Ω := C → B) e i hs ht hU hcold hμ hβ hF hw hm hε,
    bounded_ratio F (by positivity : 0 ≤ β*U/2)]
    with N h hr₀ n m S r D f K L hn heq hr hf₁ hf₂ hk hd hp hL hL' htest
  subst N
  let v := ((r * (Fintype.card B:ℝ))^Fintype.card C)⁻¹
  have hv : 0 ≤ v := by unfold v; positivity
  have hco (ω : C → B) (i) (c) : 0 < combine K ω i c := hk c (ω c) i
  have hbound := h n m S (2*v) f (fun ω z R => (∏ c, L z c (recordOf F R c)) *
    (v * test F S (β*U/2) (premium t U (Fintype.card I) M) (combine K ω) z)) (combine K) rfl heq (by positivity) hf₁ hf₂ hco
  refine le_trans (hbound ?_ ?_) (add_le_add (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (Z_pos ..).le)) le_rfl)
  · intro z R hl
    rw [← Finset.mul_sum,← Finset.mul_sum]
    have hn := prod_nonneg (s := univ) (fun c _ => hL z c (recordOf F R c))
    rcases (hf₁ R).eq_or_lt with hz|hz
    · rw [← hz]
      exact mul_nonneg hn (mul_nonneg hv (sum_nonneg fun ω _ => (test_pos S z _ hg (hco ω)).le))
    refine (hf₂ R).trans ?_
    rw [split_sum,mul_left_comm,← prod_mul_distrib]
    unfold v
    rw [le_inv_mul_iff₀ (by positivity),mul_one,← card_univ (α := C),← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) (fun c _ => htest z R hl hz c)
  · intro ω z
    have he := separate F S z (by positivity : 0 ≤ β*U/2) (hr₀ n S rfl)
      (fun c Y => L z c Y ^ 2) (fun _ _ => sq_nonneg _)
    have hb := prod_le_prod₀ (s := univ) (fun c _ => sum_nonneg fun Y _ =>
      mul_nonneg (sq_nonneg (L z c Y)) (trial_nn F c S z (by unfold dt; positivity : 0 ≤ dt (side n)*(β*U/2)) Y)) (fun c _ => hL' z c)
    rw [prod_const_one] at hb
    have hc := he.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
    simp only [prod_pow,mul_one] at hc
    exact scaled_bound (fun R => ∏ c, L z c (recordOf F R c)) (clocks S (β*U/2) z) v _ hc
  refine (mul_le_mul_of_nonneg_left (sum_le F S _ D M K hd hp) (show 0 ≤ 2*v by positivity)).trans (le_of_eq ?_)
  unfold v
  rw [mul_pow,inv_pow]
  field_simp

end AH.Census.Group
