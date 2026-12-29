module

public import Pairing.InjectKet
public import Pairing.VacuumChance
import Mathlib.Tactic.Linarith

/-! # Exact cost on the inserted box and its boundary -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open Tensor Copy Split Effective GibbsTrace

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {j : Y → X}
  (m : Move j) (hj : Function.Injective j) {C : Iso X Z} {S : Finset X}
  {v : Ket Y} {W : Op Y} (h : Start v W) (hc : Cleared j C)
local notation "L" => Tensor.left (Fock X) (Fock Z)
local notation "C'" => inject m W C
local notation "P" => front C (m.inner (pin (vac Y)))

theorem double_zero {x : X} (he : L (b x)*C = 0) : front C (pair x x) = 0 := by
  change Cᵀ * L (pair x x) * C = _
  rw [Matrix.mul_assoc,pair,map_mul,Matrix.mul_assoc,he,Matrix.mul_zero,Matrix.mul_zero]

theorem rest {x z : X} (he : L (b x)*C = 0) :
    front C (pairEnergy x z) = front C (pair z z) := by
  have h₀ : front C (countBoth x z) = 0 := by
    change Cᵀ * L (countBoth x z) * C = _
    rw [countBoth,(pair_comm ..).eq,Matrix.mul_assoc,map_mul,Matrix.mul_assoc,show pair x x = (b x)ᵀ*b x from rfl,map_mul,
      Matrix.mul_assoc,he,Matrix.mul_zero,Matrix.mul_zero,Matrix.mul_zero]
  rw [pairEnergy,map_add,map_add,h₀,add_zero,add_zero]
  change Cᵀ * L (pairGrad x z) * C = Cᵀ * L (pair z z) * C
  rw [pairGrad,pair,map_mul,map_mul,← left_t,← left_t,← Matrix.mul_assoc,← transpose_mul,
    Matrix.mul_assoc,map_sub,Matrix.sub_mul,he,zero_sub,transpose_neg,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg,transpose_mul]
  simp only [Matrix.mul_assoc]

theorem vac_b (y : Y) : b y*ground Y = 0 := by
  rw [b,Matrix.mul_assoc,c_vac,Matrix.mul_zero]

theorem both_eq {y z : Y} (he : y ≠ z) :
    countBoth y z = (b y*b z)ᵀ * (b y*b z) := by
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (b y)ᵀ,← pair,
    (d_b_comm he).eq,← Matrix.mul_assoc,← pair,(pair_comm ..).eq]; rfl

theorem pair_nn (v : Ket Y) (y : Y) : 0 ≤ bracket v (pair y y) := by
  rw [pair,← mass_mul]; exact mass_nonneg _

theorem energy_nn (v : Ket Y) {y z : Y} (he : y ≠ z) :
    0 ≤ bracket v (pairEnergy y z) := by
  rw [pairEnergy,bracket_add,bracket_add,both_eq he,pairGrad,← mass_mul,← mass_mul]
  exact add_nonneg (mass_nonneg _) (add_nonneg (mass_nonneg _) (mass_nonneg _))

include hj h
theorem stays (C : Iso X Z) {B : Op X} (hb : Commute B (m.inner W)) :
    front (inject m W C) B = front C B := by
  change (L (m.inner W)*C)ᵀ * L B * (L (m.inner W)*C) = Cᵀ * L B * C
  rw [transpose_mul,Matrix.mul_assoc _ (L B),← Matrix.mul_assoc (L B),
    (hb.map L).eq,Matrix.mul_assoc _ (L B),Matrix.mul_assoc Cᵀ,
    ← Matrix.mul_assoc (L _)ᵀ,unit m hj h,Matrix.one_mul,Matrix.mul_assoc]

theorem fixed_site (C : Iso X Z) {x : X} (hx : x ∉ Set.range j) :
    front (inject m W C) (pair x x) = front C (pair x x) := by
  apply stays m hj h
  rw [pair,b,transpose_mul]
  exact ((m.exterior hx false W).2.mul_left (m.exterior hx true W).2).mul_left (outside m hx)

include hc
theorem silent {y : Y} (hy : b y*v = 0) : L (b (j y)) * C' = 0 := by
  rw [← m.inner_b,apply_op m hj h hc (by rw [m.inner_b]; exact hc y) (vac_b _),
    hy,Matrix.zero_mul,map_zero,map_zero,Matrix.zero_mul]

theorem planted (y : Y) : front C' (pair (j y) (j y)) = bracket v (pair y y) • P := by
  rw [← m.inner_double]
  exact observe m hj h hc (by rw [m.inner_b]; exact hc y) (vac_b y)

theorem planted_link {y z : Y} (he : y ≠ z) :
    front C' (pairEnergy (j y) (j z)) = bracket v (pairEnergy y z) • P := by
  have hb : front C' (countBoth (j y) (j z)) = bracket v (countBoth y z) • P := by
    have hn : countBoth (j y) (j z) = m.inner (countBoth y z) := by
      rw [countBoth,countBoth,m.inner_mul hj,m.inner_double,m.inner_double]
    rw [hn,both_eq he]
    apply observe m hj h hc
    · rw [m.inner_mul hj,m.inner_b,m.inner_b,map_mul,Matrix.mul_assoc,hc z,Matrix.mul_zero]
    rw [Matrix.mul_assoc,vac_b,Matrix.mul_zero]
  rw [pairEnergy,pairEnergy,map_add,map_add,hb,bracket_add,bracket_add,add_smul,add_smul]
  congr 1
  rw [← m.inner_grad,pairGrad]
  apply observe m hj h hc
  · rw [map_sub,m.inner_b,m.inner_b,map_sub,Matrix.sub_mul,hc y,hc z,sub_zero]
  rw [Matrix.sub_mul,vac_b,vac_b,sub_zero]

end AH.Seed
