module

public import Pairing.Rim
public import Pairing.CutHamiltonian
import Mathlib.Tactic.Linarith

/-! # Uniform energy gain from a paired trial in a cleared region -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open Tensor Copy Split Effective GibbsTrace

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
  [AddCommGroup X] [AddCommGroup Y] {j : Y → X} {δ : I → X} {ε : I → Y}
  (m : Move j) {C : Iso X Z}
  {v : Ket Y} {W : Op Y} (h : Start v W) (hc : Cleared j C)
  (r : Rim δ ε j v) {A : Op X} (ha : A.IsSymm) (β : ℝ)
  {u : Arc X I → ℝ} {a : X → ℝ} {ν : ℝ} (hu : Mild ν u a)
local notation "C'" => inject m W C
local notation "P" => chance m C A β (vac Y)
local notation "E" => ev A β
local notation "D" => effective δ u a

omit [Fintype I] [AddCommGroup X] [AddCommGroup Y] in
theorem localize (hj : Function.Injective j) (G : X → ℝ)
    (he : ∀ x ∉ Set.range j, G x = 0) :
    ∑ x, G x = ∑ y, G (j y) := by
  rw [← Block.range_sum hj]
  apply sum_congr rfl
  intro x _
  split
  · rfl
  exact he x ‹_›

include h hc r ha hu
theorem planted_diffusion (hs : Simple ε) (hv : ν ≤ 1) :
    E (front C' (diffusion δ u)) - E (front C (diffusion δ u)) ≤
    2 * bracket v (pairK ε) * P := by
  let G (x : X) (i : I) := rate u (x,i) * (E (front C' (pairEnergy x (x+δ i))) -
    E (front C (pairEnergy x (x+δ i))))
  have he (x : X) (hx : x ∉ Set.range j) : ∑ i, G x i = 0 := by
    simp only [G,unplanted m h hc r _ hx,sub_self,mul_zero,sum_const_zero]
  simp only [diffusion,Fintype.sum_prod_type,tail,map_sum,map_smul,ev_sum,ev_smul,← sum_sub_distrib,
    ← mul_sub]
  change (∑ x, ∑ i, G x i) ≤ _
  rw [localize r.inj _ he,pairK,bracket_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro y _
  rw [bracket_sum,Finset.mul_sum,Finset.sum_mul]
  exact sum_le_sum fun i _ => link_bound m h hc r hs ha β hu hv y i

theorem planted_well :
    E (front C' (well (drift δ u a))) - E (front C (well (drift δ u a))) ≤
      -ν/2 * bracket v (double Y) * P := by
  let G (x : X) := drift δ u a x * (E (front C' (pair x x)) - E (front C (pair x x)))
  have he (x : X) (hx : x ∉ Set.range j) : G x = 0 := by
    simp only [G,fixed_site m r.inj h C hx,sub_self,mul_zero]
  simp only [well,map_sum,map_smul,ev_sum,ev_smul,← sum_sub_distrib,← mul_sub]
  change ∑ x, G x ≤ _
  rw [localize r.inj _ he]
  simp only [double,num_eq,bracket_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro y _
  unfold G
  rw [planted m r.inj h hc,double_zero (hc y),ev_smul,show E 0 = 0 by simp [ev],sub_zero,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (drift_hi δ hu _) (pair_nn v y))
    (chance_nn m r.inj ha C β _)

theorem gain (hs : Simple ε) (hv : ν ≤ 1) {c : ℝ} (h₀ : 0 ≤ c)
    (hh : 2*bracket v (pairK ε) - ν/2 * bracket v (double Y) ≤ -c)
    (hp : 1/2 ≤ P) :
    c/2 ≤ E (front C D) - E (front C' D) := by
  rw [form_eq,map_add,map_add,ev_add,ev_add]
  have he := mul_le_mul_of_nonneg_right hh (chance_nn m r.inj ha C β (vac Y))
  linarith only [he,mul_le_mul_of_nonneg_left hp h₀,planted_well m h hc r ha β hu,
    planted_diffusion m h hc r ha β hu hs hv]

end AH.Seed
