module

public import Pairing.Ordering
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Spectral projections of the number of pairs in a block -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace

variable {X Y : Type} [Fintype X] [Fintype Y] (f : Y → X)

def count : Op X := ∑ z, pair (f z) (f z)
def degree (a : Fock X) := ∑ z, if filled (f z) a then 1 else (0:ℕ)
def sector (k : ℕ) : Op X := diagonal fun a => if degree f a = k then 1 else 0

omit [Fintype X] in
theorem degree_le (a : Fock X) : degree f a ≤ Fintype.card Y := by
  simpa only [degree,sum_const,card_univ,smul_eq_mul,mul_one] using
    (sum_le_sum (s := univ) fun z _ =>
      (show (if filled (f z) a then 1 else (0:ℕ)) ≤ 1 by split <;> omega))

theorem count_eq : count f = diagonal fun a => (degree f a : ℝ) := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [count,degree,pair_diag,Matrix.sum_apply]
  simp [count,pair_diag,Matrix.sum_apply,h]

theorem sector_proj (k : ℕ) : Projection (sector f k) := by
  refine ⟨diagonal_transpose _,?_⟩
  rw [sector,diagonal_mul_diagonal]
  congr 1
  funext a
  split <;> simp

theorem sectors_sum : ∑ k ∈ range (Fintype.card Y + 1), sector f k = 1 := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [Matrix.sum_apply,sector,mem_range, Nat.lt_succ_of_le (degree_le f a)]
  simp [Matrix.sum_apply,sector,h]

theorem sector_count (k : ℕ) : count f * sector f k = (k:ℝ) • sector f k := by
  ext a b
  rw [count_eq,sector,diagonal_mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases h : a = b
  · subst b
    simp only [diagonal_apply_eq]
    split
    · rename_i he; rw [he]
    simp
  simp [h]

theorem sector_comm {B : Op X} (hc : Commute (count f) B) (k : ℕ) :
    Commute (sector f k) B := by
  rw [commute_iff_eq]
  ext a b
  rw [sector,diagonal_mul,mul_diagonal]
  by_cases h : degree f a = degree f b
  · rw [h,mul_comm]
  have e := congrArg (fun C : Op X => C a b) hc.eq
  simp only [count_eq,diagonal_mul,mul_diagonal] at e
  rw [mul_comm (B a b)] at e
  have hz := (mul_eq_mul_right_iff.mp e).resolve_left (by exact_mod_cast h)
  simp [hz]

theorem decompose {B : Op X} (hc : Commute (count f) B) :
    ∑ k ∈ range (Fintype.card Y + 1), (sector f k)ᵀ * B * sector f k = B := by
  have e (k : ℕ) : (sector f k)ᵀ * B * sector f k = B * sector f k := by
    rw [(sector_proj f k).t,(sector_comm f hc k).eq,mul_assoc,(sector_proj f k).sq]
  simp only [e,← Matrix.mul_sum,sectors_sum,mul_one]

variable {f} (hf : Function.Injective f)
include hf

theorem count_ad (i : Y) : ad (count f) (b (f i)) = -b (f i) := by
  rw [count,ad_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [ad,d_b_zero,b_d,zero_sub]
  intro j _ h
  rw [ad,(d_b_comm (hf.ne h)).eq,sub_self]

theorem moves_comm (i j : Y) : Commute (count f) (pair (f i) (f j)) := by
  have ht : (count f)ᵀ = count f := by simp only [count,transpose_sum,pair_t]
  have h := congrArg Matrix.transpose (count_ad hf i)
  rw [ad,transpose_sub,transpose_mul,transpose_mul,ht,transpose_neg] at h
  have e : ad (count f) (b (f i))ᵀ = (b (f i))ᵀ := by rw [ad,← neg_sub, h,neg_neg]
  apply sub_eq_zero.mp
  change ad _ _ = 0
  rw [pair,ad_mul',e,count_ad hf,mul_neg,add_neg_cancel]

theorem grad_comm (i j : Y) : Commute (count f) (pairGrad (f i) (f j)) := by
  rw [pairGrad_eq]
  exact ((moves_comm hf ..).add_right (moves_comm hf ..)).sub_right
    ((moves_comm hf ..).add_right (moves_comm hf ..))

end AH.Block
