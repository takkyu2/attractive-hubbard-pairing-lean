module

public import Pairing.Vacuum
public import Pairing.Entropy
public import Pairing.Periodize
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Pullbacks of local observables on each leg of the exchange -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker

namespace AH.Copy.Move
open GibbsTrace Tensor Block
variable {X Y : Type} [Fintype X] [Fintype Y] {f : Y → X} (m : Move f)
local notation "U" => m.isometry
local notation "L" => Tensor.left (Fock X) (Fock Y)
local notation "R₀" => Tensor.right (Fock X) (Fock Y)

def outer : Op X →ₗ[ℝ] Op X where
  toFun A := Uᵀ * L A * U
  map_add' A B := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' r A := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

def inner : Op Y →ₗ[ℝ] Op X where
  toFun B := Uᵀ * R₀ B * U
  map_add' A B := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' r A := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem inner_num (s : Bool) (y : Y) : R₀ (num s y) * U = U * num s (f y) := by
  apply m.intertwine
  rw [← aux_num]
  have e := m.moved y s
  rw [m.compose (m.transpose e) e,left_t,← map_mul]; rfl

theorem inner_double (y : Y) : m.inner (pair y y) = pair (f y) (f y) := by
  apply m.pullback
  rw [← num_eq,← num_eq,map_mul,Matrix.mul_assoc,m.inner_num,← Matrix.mul_assoc,m.inner_num,
    Matrix.mul_assoc]

theorem inner_mismatch (y : Y) : m.inner (mismatch y) = mismatch (f y) := by
  have h (s : Bool) := m.pullback (m.inner_num s y)
  have e (s : Bool) : m.inner (num s y) = num s (f y) := h s
  rw [mismatch_expand false,mismatch_expand false,Bool.not_false,num_eq,num_eq,
    map_sub,map_add,map_add,e,e,m.inner_double]

theorem inner_pair (y : Y) : m.T * R₀ (b y) * m.Tᵀ = L (b (f y)) := by
  rw [← aux_pair,m.compose (m.moved y true) (m.moved y false),← map_mul]; rfl

theorem inner_grad (y z : Y) : m.inner (pairGrad y z) = pairGrad (f y) (f z) := by
  have e : m.T * R₀ (b y-b z) * m.Tᵀ = L (b (f y)-b (f z)) := by
    rw [map_sub,Matrix.mul_sub,Matrix.sub_mul,m.inner_pair,m.inner_pair,map_sub]
  apply m.pullback
  apply m.intertwine
  rw [pairGrad,pairGrad,map_mul,← right_t,m.compose (m.transpose e) e,left_t,← map_mul]

variable (hf : Function.Injective f)
include hf

theorem outer_num (s : Bool) (x : X) :
    L (num s x) * U = if x ∈ Set.range f then 0 else U * num s x := by
  split
  · rename_i h
    obtain ⟨y,rfl⟩ := h
    rw [num,map_mul,Matrix.mul_assoc,m.removed hf,Matrix.mul_zero]
  rename_i h
  apply m.intertwine
  have e := m.fixed h s
  rw [num,map_mul,← left_t,m.compose (m.transpose e) e,left_t]

theorem outer_occupation (s : Bool) (x : X) :
    m.outer (num s x) = if x ∈ Set.range f then 0 else num s x := by
  change Uᵀ * L (num s x) * U = _
  rw [Matrix.mul_assoc,m.outer_num hf]
  split
  · rw [Matrix.mul_zero]
  rw [← Matrix.mul_assoc,m.iso,Matrix.one_mul]

theorem outer_double (x : X) :
    m.outer (pair x x) = if x ∈ Set.range f then 0 else pair x x := by
  change Uᵀ * L (pair x x) * U = _
  rw [← num_eq,map_mul,Matrix.mul_assoc,Matrix.mul_assoc,m.outer_num hf]
  split
  · rw [Matrix.mul_zero,Matrix.mul_zero]
  rename_i hx
  rw [← Matrix.mul_assoc _ U,m.outer_num hf,ite_eq_right hx,← Matrix.mul_assoc,← Matrix.mul_assoc,
    m.iso,Matrix.one_mul]

theorem outer_hop (s : Bool) (x y : X) :
    m.outer (hop s x y) = if x ∈ Set.range f ∨ y ∈ Set.range f then 0 else hop s x y := by
  change Uᵀ * L (hop s x y) * U = _
  by_cases hy : y ∈ Set.range f
  · obtain ⟨z,rfl⟩ := hy
    rw [ite_eq_left (Or.inr (Set.mem_range_self z)),hop,map_mul,Matrix.mul_assoc,
      Matrix.mul_assoc,m.removed hf,Matrix.mul_zero,Matrix.mul_zero]
  by_cases hx : x ∈ Set.range f
  · obtain ⟨z,rfl⟩ := hx
    rw [ite_eq_left (Or.inl (Set.mem_range_self z)),hop,map_mul,← left_t,
      ← Matrix.mul_assoc,← transpose_mul,m.removed hf,transpose_zero,Matrix.zero_mul,Matrix.zero_mul]
  rw [ite_eq_right (not_or.mpr ⟨hx,hy⟩)]
  apply m.pullback
  apply m.intertwine
  rw [hop,map_mul,← left_t,m.compose (m.transpose (m.fixed hx s)) (m.fixed hy s),left_t]

end AH.Copy.Move
