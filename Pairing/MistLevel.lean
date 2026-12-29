module

public import Pairing.MistProb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing the tour entropy and the enumeration of source scales -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

variable {P D A B U : Finset (Site n)}

def index (i k : ℕ) := 16*((i+1)*k)
def reserveFor (δ : ℕ) := 32*(δ+2)+64

theorem index_le (i : ℕ) (hk : 0 < k) : i < index i k ∧ k ≤ index i k := by
  unfold index
  have h₁ := Nat.le_mul_of_pos_right (i+1) hk
  have h₂ := Nat.le_mul_of_pos_left k (show 0 < i+1 by omega)
  omega

theorem index_size (i : ℕ) (hk : 0 < k) :
    width i*k + 2^i ≤ 2^index i k := by
  have hw : 2^i ≤ width i := Nat.pow_le_pow_right (by decide) (by omega : i ≤ 12+3*i)
  have ha : width i*k ≤ 2^(12+3*i+k) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := k)).le
  have hb := hw.trans ((Nat.le_mul_of_pos_right _ hk).trans ha)
  have hc : 12+3*i+k+1 ≤ index i k := by
    unfold index
    have ht := Nat.le_mul_of_pos_right (i+1) hk
    have hu := Nat.le_mul_of_pos_left k (show 0 < i+1 by omega)
    omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
  rw [pow_succ]
  omega

theorem unit_charge (δ i : ℕ) : (2:ℝ)^8 * toll (reserveFor δ) i ≤ tax (32*(δ+2)) i := by
  rw [toll,width,Nat.cast_pow,Nat.cast_ofNat,show (64:ℝ) = 2^6 by norm_num,← pow_mul,
    ← pow_add,mul_left_comm,← pow_add,mul_comm]
  exact twoinv (by unfold reserveFor; nlinarith)

theorem charge_le (δ i : ℕ) (hk : 0 < k) :
    boost i (2*(width i*k)) * toll (reserveFor δ) i ^ k ≤ tax (δ+2) (index i k) := by
  have he : boost i (2*(width i*k)) = ((2:ℝ)^8)^k := by
    rw [boost,show 2*(width i*k) = width i*(2*k) by ring,
      Nat.mul_div_cancel_left _ (width_pos i),← pow_mul]
    congr 1
    omega
  rw [he,← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (by positivity) (toll_nn ..)) (unit_charge δ i) k).trans ?_
  rw [tax,tax,inv_pow,← pow_mul]
  refine (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_two_bound ?_)
  have hh := Nat.mul_pos (show 0 < i+1 by omega) hk
  have h₁ := Nat.mul_le_mul_left (δ+2)
    (show index i k+1 ≤ 32*((i+1)*k) by unfold index; omega)
  exact h₁.trans_eq (by ring)

end AH.Risk
