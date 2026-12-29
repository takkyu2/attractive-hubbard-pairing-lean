module

public import Pairing.GroupCost
public import Pairing.GroupMixture
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Simultaneous exceptions in distinct regions under the physical clock measure -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census.Group
open Records

variable {J X I C B : Type} [Fintype C] [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  [Fintype B] [Nonempty B] (e : J ↪ X) (i : I) {δ : I → X}
  {t U μ β ε : ℝ} {F : J → C} {M : ℕ}

theorem exceptions (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (r D : ℝ) (f : Tape n J → ℝ)
      (K : C → B → Coord n → ℝ),
      N = side n → side n = m+m → 0 < r → (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ c b i, 0 < K c b i) → duration S (β*scale t U) ≤ D →
      (∀ c b, power S (β*scale t U) (K c b) ≤ D) →
      (∀ z R, legal e δ S z R → 0 < f R → ∀ c, r * Fintype.card B ≤
        ∑ b, portion F c S (β*U/2) (premium t U (Fintype.card I) M) z (K c b)) →
      sample e S δ t U μ β i f ≤ (2*Z δ t U μ β) *
        ((r⁻¹)^Fintype.card C * ceilingCost S D (Fintype.card I) M J) + ε := by
  let _ : Nonempty I := ⟨i⟩
  have hg : 0 < premium t U (Fintype.card I) M := by unfold premium; positivity
  filter_upwards [mixture (Ω := C → B) e i hs ht hU hcold hμ hβ hF hw hm hε]
    with N h n m S r D f K hn heq hr hf₁ hf₂ hk hd hp htest
  let v := ((r * (Fintype.card B:ℝ))^Fintype.card C)⁻¹
  have hv : 0 ≤ v := by unfold v; positivity
  have hco (ω : C → B) (i) (c) : 0 < combine K ω i c := hk c (ω c) i
  have hbound := h n m S v f (fun ω z _ => v * test F S (β*U/2)
    (premium t U (Fintype.card I) M) (combine K ω) z) (combine K) hn heq hv hf₁ hf₂ hco
  refine le_trans (hbound ?_ ?_) (add_le_add (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (Z_pos ..).le)) le_rfl)
  · intro z R hl
    rw [← Finset.mul_sum]
    rcases (hf₁ R).eq_or_lt with hz|hz
    · rw [← hz]
      exact mul_nonneg hv (sum_nonneg fun ω _ => (test_pos S z _ hg (hco ω)).le)
    refine (hf₂ R).trans ?_
    rw [split_sum]
    unfold v
    rw [le_inv_mul_iff₀ (by positivity),mul_one,← card_univ (α := C),← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) (fun c _ => htest z R hl hz c)
  · intro ω z
    rw [← Finset.mul_sum,clocks_one _ _ (by positivity),mul_one]
  refine (mul_le_mul_of_nonneg_left (sum_le F S _ D M K hd hp) hv).trans (le_of_eq ?_)
  unfold v
  rw [← mul_assoc,mul_pow,inv_pow]
  field_simp

end AH.Census.Group
