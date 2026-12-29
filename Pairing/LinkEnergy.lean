module

public import Pairing.Link
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The diagonal part of the completed square

Spin exchange is dominated exactly by the mismatch terms. No
strong-coupling or temperature restriction enters this bond inequality.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace
variable {X : Type} [Fintype X] {x y : X}

theorem count_t (x y : X) : (countBoth x y)ᵀ = countBoth x y := by
  rw [countBoth,transpose_mul,pair_t,pair_t,← (pair_comm ..).eq]

theorem count_sq (x y : X) : countBoth x y * countBoth x y = countBoth x y := by
  rw [countBoth,mul_assoc,← mul_assoc (pair y y),(pair_comm y x).eq,
    mul_assoc (pair x x),pair_sq,← mul_assoc,pair_sq]

theorem num_pair (s : Bool) (x : X) : num s x * pair x x = pair x x := by
  rw [← num_eq]
  cases s
  · rw [← mul_assoc,n_sq]
  · rw [← mul_assoc,commute_n true,mul_assoc,n_sq]

theorem num_pair_comm (s : Bool) (x y : X) :
    Commute (num s x) (pair y y) := by
  rw [← num_eq]
  exact (show Commute (num s x) (num false y) from commute_n ..).mul_right (commute_n ..)

theorem nums_count (s : Bool) (x y : X) :
    num s x * num s y * countBoth x y = countBoth x y := by
  rw [countBoth,mul_assoc,← mul_assoc (num s y),(num_pair_comm s y x).eq,
    mul_assoc (pair x x),num_pair,← mul_assoc,num_pair]

variable {A : Op X} (ha : A.IsSymm) (β : ℝ)
include ha

theorem count_nonneg (x y : X) : 0 ≤ ev A β (countBoth x y) := by
  simpa only [count_t,count_sq] using ev_square ha β (countBoth x y)

theorem count_le (s : Bool) (x y : X) :
    ev A β (countBoth x y) ≤ ev A β (num s x * num s y) := by
  have h (z : X) := (num_symm s z).eq
  let Q := num s x * num s y
  have ht : Qᵀ = Q := by unfold Q; rw [transpose_mul,h,h,commute_n]
  have he : Q * Q = Q := by
    unfold Q
    rw [mul_assoc,← mul_assoc (num s y),commute_n s s y x,mul_assoc (num s x),n_sq,
      ← mul_assoc,n_sq]
  have hd : Q * countBoth x y = countBoth x y := nums_count ..
  have hd' := congrArg Matrix.transpose hd
  rw [transpose_mul,count_t,ht] at hd'
  have hu := ev_square ha β (Q - countBoth x y)
  rw [transpose_sub,ht,count_t,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,he,hd,hd',
    count_sq,sub_self,sub_zero,ev_sub] at hu
  exact sub_nonneg.mp hu

theorem exchange_le (h : x ≠ y) : 2 * ev A β (exchange x y) ≤ ev A β (mismatch x) := by
  have h₀ : Bound (exchange x y) 1 := (hop_bound ..).unit_mul (hop_bound ..)
  have hk := pow_le_pow_left₀ (rms_nonneg ..) (rms_contract ha β h₀ (sing true x)) 2
  rw [exchange_right h,rms_sq ha,rms_sq ha,sing_t,sing_sq] at hk
  have he := ev_square ha β (sing false x - exchange x y)
  rw [transpose_sub,sing_t,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    sing_sq,exchange_left h, ev_sub,ev_sub,ev_sub,← ev_t ha β ((exchange x y)ᵀ * sing false x),
    transpose_mul,sing_t,transpose_transpose,exchange_left h] at he
  rw [mismatch,ev_add]
  linarith only [hk,he]

theorem link_energy (h : x ≠ y) :
    ev A β (link x y * link x y) + 2 * ev A β (pairEnergy x y) ≤
      2 * (ev A β (siteN x) + ev A β (siteN y)) := by
  have e : ev A β (exchange y x) = ev A β (exchange x y) := by
    rw [← exchange_t,ev_t ha]
  have q (z : X) : ev A β (siteN z) = ev A β (mismatch z) + 2*ev A β (pair z z) := by
    rw [siteN,site_decomposition,ev_add,ev_add,two_mul]
  have hl := exchange_le ha β h.symm
  rw [e] at hl
  rw [link_sq h,pairEnergy,pairGrad_eq]
  simp only [ev_sub,ev_add,e]
  linarith only [q x,q y,exchange_le ha β h,hl,count_le ha β false x y,count_le ha β true x y]

theorem pairEnergy_nonneg (x y : X) : 0 ≤ ev A β (pairEnergy x y) := by
  rw [pairEnergy,ev_add,ev_add]
  exact add_nonneg (ev_square ha β _) (add_nonneg (count_nonneg ha β ..) (count_nonneg ha β ..))

end AH
