module

public import Pairing.PairAlgebra
public import Pairing.OneBody
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Hard-core pair gas with electrons at singly occupied sites

The reference controls the entropy in the variational bound. The exact
electron Hamiltonian remains in the Gibbs average being estimated.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace AH
namespace Walk
open GibbsTrace
variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
variable (δ : I → X) (τ z r : ℝ)

def jumps : Op X := ∑ x, ∑ j : Dir I, (q x)ᵀ * q (near δ x j)
def refHam := rate I τ z • double X + r • defects X - τ • jumps δ
def reference := τ • (∑ x, ∑ i, pairGrad x (x+δ i)) + z • double X + r • defects X

omit [AddCommGroup X] in
theorem q_pos (x : X) : Entries (q x) := by
  intro i j
  rw [q_entry]
  split <;> norm_num

omit [AddCommGroup X] in
theorem num_pos (s : Bool) (x : X) : Entries (num s x) := by
  intro i j
  rw [num_diag, diagonal_apply]
  split_ifs <;> norm_num

omit [AddCommGroup X] in
theorem siteN_pos (x : X) : Entries (siteN x) := (num_pos false x).add (num_pos true x)

theorem jumps_pos : Entries (jumps δ) :=
  Entries.sum _ fun x _ => Entries.sum _ fun j _ => (q_pos x).t.mul (q_pos (near δ x j))

theorem ref_metzler (hτ : 0 ≤ τ) : Metzler (-refHam δ τ z r) := by
  rw [refHam,neg_sub]
  apply ((Metzler.of_entries (jumps_pos δ)).smul hτ).sub_diag
  intro i j h
  simp [defects_eq,N,double,num_diag,Matrix.sum_apply,h]

theorem jumps_symm : (jumps δ).IsSymm := by
  simp only [IsSymm,jumps,transpose_sum,transpose_mul,transpose_transpose]
  exact sum_near_rev δ (fun x y => (q x)ᵀ * q y)

omit [AddCommGroup X] in
theorem defects_symm (X : Type) [Fintype X] : (defects X).IsSymm := by
  simp only [IsSymm,defects,transpose_sum,mismatch_t]

theorem ref_symm : (refHam δ τ z r).IsSymm := by
  simp only [IsSymm,refHam,transpose_sub,transpose_add,transpose_smul,
    (double_symm X).eq,(defects_symm X).eq,(jumps_symm δ).eq]

theorem ad_jumps (x : X) :
    ad (jumps δ) (q x) = (siteN x-1) * ∑ j : Dir I, q (near δ x j) := by
  rw [jumps,ad_sum,sum_eq_single x]
  · rw [ad_sum, Finset.mul_sum]
    exact sum_congr rfl (fun j _ => by rw [q_hop_ad,ite_eq_left rfl])
  · intro y _ h
    simp only [ad_sum,q_hop_ad,ite_eq_right h,sum_const_zero]
  simp

theorem ref_comm (x : X) :
    ad (refHam δ τ z r) (q x) =
      actOn (B δ τ z) q x - τ • (siteN x * ∑ j : Dir I, q (near δ x j)) := by
  rw [refHam,ad_sub,ad_add,ad_smul,ad_smul,ad_smul,q_double_ad,q_defects_ad,ad_jumps,
    Matrix.sub_mul,one_mul,B_act]
  module

theorem gradient_identity :
    (reorder X).act (∑ x, ∑ i, pairGrad x (x+δ i)) =
      (2 * (Fintype.card I : ℝ)) • double X - jumps δ := by
  have hm : (∑ x, ∑ _j : Dir I, pair x x) = (2 * (Fintype.card I : ℝ)) • double X := by
    simp only [double,num_eq,sum_const,card_univ,dir_card,← Finset.smul_sum,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul,Nat.cast_ofNat]
  have hn : (∑ x, ∑ j : Dir I, pair (near δ x j) (near δ x j)) =
      (2 * (Fintype.card I : ℝ)) • double X :=
    (sum_near_rev δ (fun x _ => pair x x)).trans hm
  have eq := congrArg (reorder X).act (sum_near_twice δ pairGrad pairGrad_symm)
  have hf : (∑ x, ∑ j, (q (near δ x j))ᵀ * q x) = jumps δ :=
    sum_near_rev δ (fun x y => (q x)ᵀ * q y)
  have he (x y : X) : (reorder X).act (pairGrad x y) =
      pair x x + pair y y - ((q x)ᵀ * q y + (q y)ᵀ * q x) := by
    rw [pairGrad_eq,map_sub,map_add,map_add,reorder_pair,reorder_pair,q_pair,q_pair]
  rw [map_add] at eq
  conv_lhs at eq =>
    simp only [map_sum,he,sum_sub_distrib,sum_add_distrib,hm,hn,hf]
  have ht := congrArg (fun M : Op X => (1/2:ℝ) • M) eq.symm
  change (1/2:ℝ) • (_ + _) = (1/2:ℝ) • (_ + _ - (jumps δ + jumps δ)) at ht
  convert ht using 1 <;> module

theorem reorder_reference :
    (reorder X).act (reference δ τ z r) = refHam δ τ z r := by
  rw [reference,map_add,map_add,map_smul,map_smul,map_smul,reorder_defects,
    reorder_double,gradient_identity,refHam,rate]
  module

end Walk
end AH
