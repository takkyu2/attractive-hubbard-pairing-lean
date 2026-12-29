module

public import Pairing.JointCAR
public import Pairing.Tensor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The vacuum leg of the compression and exchange of a block -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Copy
open GibbsTrace Tensor

variable {X Y : Type} [Fintype X] [Fintype Y]

abbrev Iso (X Y : Type) := Matrix (Space X Y) (Fock X) ℝ

def embed (X Y : Type) : Iso X Y := Matrix.of fun p i => if p = (i,vac Y) then 1 else 0

theorem embed_right (A : Matrix2 X Y) (i : Space X Y) (j : Fock X) :
    (A * embed X Y) i j = A i (j,vac Y) := by
  simp [Matrix.mul_apply,embed]

theorem embed_unit (X Y : Type) [Fintype X] [Fintype Y] :
    (embed X Y)ᵀ * embed X Y = 1 := by
  ext i j
  simp [Matrix.mul_apply,embed,Matrix.one_apply,Function.swap,eq_comm]

theorem left_embed (B : Op X) :
    left (Fock X) (Fock Y) B * embed X Y = embed X Y * B := by
  ext ⟨a,b⟩ j
  rw [embed_right]
  change (B ⊗ₖ (1 : Op Y)) (a,b) (j,vac Y) = _
  by_cases h : b = vac Y
  · simp [h,Matrix.mul_apply,embed]
  simp [h,Matrix.mul_apply,embed]

theorem aux_embed (i : Mode Y) : aux X i * embed X Y = 0 := by
  have h (b : Fock Y) : a i b (vac Y) = 0 := by
    have e := congrArg (fun D : Matrix (Fock Y) Unit ℝ => D b ()) (c_vac i.2 i.1)
    simpa only [a,Matrix.mul_apply,ground,of_apply,mul_ite,mul_one,mul_zero,
      sum_ite_eq',mem_univ,ite_true,Matrix.zero_apply] using e
  ext ⟨a,b⟩ j
  rw [embed_right,aux,kronecker_apply,h,mul_zero,Matrix.zero_apply]

theorem aux_pair (y : Y) :
    aux X (y,true) * aux X (y,false) = right (Fock X) (Fock Y) (b y) := by
  rw [aux,aux,← mul_kronecker_mul,grade_sq]; rfl

theorem aux_num (y : Y) (s : Bool) :
    (aux X (y,s))ᵀ * aux X (y,s) = right (Fock X) (Fock Y) (num s y) := by
  rw [aux,kron_t,← mul_kronecker_mul,grade_t,grade_sq]; rfl

variable {f : Y → X}

structure Move (f : Y → X) where
  T : Matrix2 X Y
  unit : Tᵀ*T = 1
  unit' : T*Tᵀ = 1
  exchange : ∀ i : Labels X Y, T * joint i * Tᵀ = joint (swap f i)

theorem exists_move (hf : Function.Injective f) : Nonempty (Move f) := by
  obtain ⟨S,hS,hT,e⟩ := implement hf
  exact ⟨⟨S,hS,hT,e⟩⟩

namespace Move
variable (m : Move f)

def isometry := m.Tᵀ * embed X Y

theorem iso : m.isometryᵀ*m.isometry = 1 := by
  rw [isometry,transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc m.T,m.unit',
    Matrix.one_mul,embed_unit]

theorem pull {A B : Matrix2 X Y} (h : m.T*A*m.Tᵀ = B) :
    A*m.isometry = m.Tᵀ*(B*embed X Y) := by
  rw [isometry,← h,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,m.unit,Matrix.one_mul]

theorem intertwine {A : Matrix2 X Y} {B : Op X}
    (h : m.T*A*m.Tᵀ = left (Fock X) (Fock Y) B) :
    A*m.isometry = m.isometry*B := by
  rw [m.pull h,left_embed,isometry,Matrix.mul_assoc]

theorem pullback {A : Matrix2 X Y} {B : Op X}
    (h : A*m.isometry = m.isometry*B) : m.isometryᵀ*A*m.isometry = B := by
  rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,m.iso,Matrix.one_mul]

theorem compose {A B C D : Matrix2 X Y} (ha : m.T*A*m.Tᵀ = C) (hb : m.T*B*m.Tᵀ = D) :
    m.T*(A*B)*m.Tᵀ = C*D := by
  rw [← ha,← hb,Matrix.mul_assoc (m.T*A),← Matrix.mul_assoc m.Tᵀ,← Matrix.mul_assoc m.Tᵀ,
    m.unit,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem transpose {A B : Matrix2 X Y} (h : m.T*A*m.Tᵀ = B) :
    m.T*Aᵀ*m.Tᵀ = Bᵀ := by
  rw [← h,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem moved (y : Y) (s : Bool) :
    m.T * aux X (y,s) * m.Tᵀ = left (Fock X) (Fock Y) (c s (f y)) :=
  m.exchange (.inr (y,s))

theorem fixed {x : X} (hx : x ∉ Set.range f) (s : Bool) :
    m.T * left (Fock X) (Fock Y) (c s x) * m.Tᵀ = left (Fock X) (Fock Y) (c s x) := by
  have e := m.exchange (.inl (x,s))
  rw [outside f hx] at e
  exact e

theorem removed (hf : Function.Injective f) (y : Y) (s : Bool) :
    left (Fock X) (Fock Y) (c s (f y)) * m.isometry = 0 := by
  have e := m.exchange (.inl (f y,s))
  rw [inside hf] at e
  exact (m.pull e).trans (by change m.Tᵀ * (aux X (y,s) * embed X Y) = _; rw [aux_embed,Matrix.mul_zero])

end Move
end AH.Copy
