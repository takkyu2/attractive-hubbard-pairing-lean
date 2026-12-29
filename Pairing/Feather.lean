module

public import Pairing.SeedCost
public import Pairing.Shapes
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tapering a correlated paired trial by coherent separation into two registers -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open Jastrow Split Copy Effective

variable {X I : Type} [Fintype X] {C : Iso X X} {p q : X → ℝ} {g : ℝ}
  (d : Divider id p q C) (hq : ∀ x, (q x)^2 ≤ 1)

theorem sum_sq (u v : Ket X) :
    mass (u+v) ≤ 2*mass u + 2*mass v := by
  rw [mass_sum,mass_sum,mass_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun a _ => by
    rw [Matrix.add_apply]
    linarith only [sq_nonneg (u a () - v a ())]

include d hq
theorem feather (u : Ket X) {x z : X} (he : x ≠ z) (hb : (q x-q z)^2 ≤ g) :
    bracket u (front C (pairEnergy x z)) ≤
      2*bracket u (pairEnergy x z) + 2*g*bracket u (pair z z) := by
  have hh : (q x*q z)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) (hq z)).trans (hq x)
  have ha := mul_le_of_le_one_left (show 0 ≤ bracket u (countBoth x z) by
    rw [both_eq he,← mass_mul]; exact mass_nonneg _) hh
  have h₀ : 0 ≤ bracket u (countBoth x z) := by
    rw [both_eq he,← mass_mul]; exact mass_nonneg _
  have hn : bracket u (Split.grad q x z) ≤
      2*bracket u (pairGrad x z) + 2*g*bracket u (pair z z) := by
    have he' : (q x • b x - q z • b z)*u =
        q x • ((b x - b z)*u) + (q x-q z) • (b z*u) := by
      rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul]
      module
    rw [Split.grad,pairGrad,pair,← mass_mul,← mass_mul,← mass_mul,he']
    apply (sum_sq _ _).trans
    rw [mass_smul,mass_smul]
    linarith only [mul_le_of_le_one_left (mass_nonneg ((b x-b z)*u)) (hq x),
      mul_le_mul_of_nonneg_right hb (mass_nonneg (b z*u))]
  rw [pairEnergy,map_add,map_add,d.gradient_outer,d.both_outer he,bracket_add,
    bracket_add,bracket_smul,bracket_add,bracket_add]
  linarith only [ha,h₀,hn]

variable [AddCommGroup X] [Fintype I] {δ : I → X} {f : X → X → ℝ} {a M : ℝ}
  (hf : Shape δ f a M) (ha : 0 < a)
local notation "u₀" => vector f (Real.sqrt a)
include hf ha

omit d hq [Fintype I] in
theorem occ (x : X) :
    a/2 * mass u₀ ≤ bracket u₀ (pair x x) ∧ bracket u₀ (pair x x) ≤ a * mass u₀ := by
  obtain ⟨D,h,hD⟩ := hf.sparse x
  have he := occupied_lower (Real.sqrt a) hf.toProfile x h (by rwa [Real.sq_sqrt ha.le])
  have hh := single_cap (Real.sqrt a) hf.toProfile x
  rw [Real.sq_sqrt ha.le,E_pair _ (paired f (Real.sqrt a))] at hh
  rw [Real.sq_sqrt ha.le] at he
  exact ⟨he,hh⟩

theorem taper (hs : Simple δ) (hd : Fintype.card I ≤ 3) (hm : 1 ≤ M)
    (hb : ∀ x i, (q x-q (x+δ i))^2 ≤ g) (hg : 0 ≤ g) :
    bracket u₀ (front C (pairK δ)) ≤
      (3168 * a^2/M + 6*g*a) * (Fintype.card X * mass u₀) := by
  have he (x : X) (i : I) : bracket u₀ (front C (pairEnergy x (x+δ i))) ≤
      (1056*a^2/M + 2*g*a) * mass u₀ := by
    apply (feather d hq _ (show x ≠ x+δ i from
      (show x+δ i ≠ x by simpa using hs.nz i).symm) (hb x i)).trans
    have hh := trial_link hf ha hs x i
    rw [div_eq_mul_inv] at hh ⊢
    linarith only [hh,mul_le_mul_of_nonneg_left (occ hf ha (x+δ i)).2 hg]
  simp only [pairK,map_sum,bracket_sum]
  apply (sum_le_sum fun x _ => sum_le_sum fun i _ => he x i).trans
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have hd' : (Fintype.card I:ℝ) ≤ 3 := by exact_mod_cast hd
  have hp := zero_lt_one.trans_le hm
  have hv := positive f (Real.sqrt a)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd'
    (by positivity : 0 ≤ (1056*a^2/M+2*g*a)*mass u₀)) (Nat.cast_nonneg (Fintype.card X))).trans_eq
  ring

end AH.Seed
