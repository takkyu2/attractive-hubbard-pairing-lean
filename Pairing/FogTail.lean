module

public import Pairing.Fog
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A geometric cost per unit of radius for disjoint witnesses -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Records Spectral Filter Topology Panel

variable {X I C : Type} [AddCommGroup X] [Fintype I] {δ : I → X} {n l m k : ℕ}
  {g : Grid δ (side l)} {Ω : Finset (Bond m X)}
  {V : Finset (Label m X)} {D : C → Finset (Label m X)} {r : C → ℕ}

variable [Fintype C] [Nonempty C] {A : ℕ} {b q : ℝ}

omit [AddCommGroup X] in
theorem fog_cost {Z : ℝ} (hZ : 0 ≤ Z) (hb : 0 < b)
    (hw : ∀ c, (D c).card ≤ A) (hr : ∀ c, 0 < r c)
    (ha : (A:ℝ) * (65536 / b^5) ≤ 1) (hq : 4*Real.exp 1/b ≤ q) :
    4*Z * Real.exp ((univ.biUnion D).card * (65536/b^5)) / b^(∑ c, r c) ≤
      Z * q^(∑ c, r c) := by
  have hr' : 0 < ∑ c, r c := sum_pos (fun c _ => hr c) univ_nonempty
  have h₁ : (univ.biUnion D).card ≤ ∑ c, r c * A := by
    refine card_biUnion_le.trans (sum_le_sum fun c _ => (hw c).trans ?_)
    exact (one_mul A).symm.le.trans (Nat.mul_le_mul_right A (hr c))
  have h₂ : ((univ.biUnion D).card:ℝ) * (65536/b^5) ≤ (↑(∑ c, r c):ℝ)*1 := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (by positivity)).trans ?_
    rw [← sum_mul,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
  have h₃ := Real.exp_le_exp.mpr h₂
  rw [Real.exp_nat_mul 1 (∑ c, r c)] at h₃
  have hh : (4:ℝ) ≤ 4^(∑ c, r c) := le_self_pow₀ (by norm_num) hr'.ne'
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hq (∑ c, r c)) hZ)
  rw [div_pow,mul_pow,← mul_div_assoc Z,← mul_assoc Z,mul_comm Z]
  exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hh hZ)
    h₃ (Real.exp_pos _).le (by positivity)) (by positivity)

variable [Fintype X] {t U μ β : ℝ} (i : I)

theorem fog_tail (g : Grid δ (side l)) (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 128*(side m:ℝ)*Real.log b ≤ β*U)
    (hw : (A:ℝ) * (65536 / b^5) ≤ 1) (hq : 4*Real.exp 1/b ≤ q) :
    ∀ᶠ N in atTop, ∀ (n k j : ℕ), N = side n → side n = j+j → side n = side m*k → 0 < k →
      ∀ (D : C → Finset (Label m X)) (r : C → ℕ) (E : Finset (Record X (side n))),
        spaced g D r → (∀ c, (D c).card ≤ A) → (∀ c, 0 < r c) →
        (∀ T ∈ E, ∀ c, fog g (shadow g t U μ β b i m k T) (D c) (r c)) →
        ∑ T ∈ E, original δ t U μ β i T ≤ Z δ t U μ β * q^(∑ c, r c) := by
  filter_upwards [shadow_length g i hs hd ht hU hμ hβ hb hc ha] with N h n k j hn he he' hk
    D r E hs' hD hr hf
  apply le_trans _ ((h n k j hn he he' hk (univ.biUnion D) _ E fun T hT =>
    fog_sum hs' (hf T hT)).trans (fog_cost (Z_pos ..).le (by linarith) hD hr hw hq))
  apply sum_le_sum
  intro T _
  rw [original,grid_value,probMass]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)

end AH.Sweep.Beacon
