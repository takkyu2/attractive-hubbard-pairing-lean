module

public import Pairing.Budget
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditioning on what remains after a pair is removed

A projection onto configurations with no remaining pair in the box
accounts for at most one pair. All other configurations have a pin at
an occupied site. The argument needs neither labels nor a sign choice
for particles on the complement.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

variable {X α : Type} [Fintype X]

structure Projection (P : Op X) : Prop where
  t : Pᵀ = P
  sq : P * P = P

namespace Projection

variable {A P Q : Op X}

theorem one (X : Type) [Fintype X] : Projection (1 : Op X) := ⟨transpose_one,one_mul _⟩

theorem prod (p : Projection P) (q : Projection Q) (h : Commute P Q) : Projection (P*Q) := by
  constructor
  · rw [transpose_mul,p.t,q.t,h.eq]
  rw [mul_assoc,← mul_assoc Q,← h.eq,mul_assoc P,q.sq,← mul_assoc,p.sq]

theorem compl (p : Projection P) : Projection (1-P) := by
  constructor
  · rw [transpose_sub,transpose_one,p.t]
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,p.sq,sub_self,sub_zero]

theorem pos (p : Projection P) (ha : A.IsSymm) (β : ℝ) : 0 ≤ ev A β P := by
  simpa only [p.t,p.sq] using ev_square ha β P

theorem le_one (p : Projection P) (ha : A.IsSymm) (β : ℝ) : ev A β P ≤ 1 := by
  have he := p.compl.pos ha β
  rwa [ev_sub,ev_one ha,sub_nonneg] at he

theorem sum [Fintype α] {f : α → Op X} (h : ∀ i, Projection (f i))
    (e : ∀ i j, i ≠ j → f i * f j = 0) : Projection (∑ i, f i) := by
  constructor
  · simp only [transpose_sum,(h _).t]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,sum_eq_single i,(h i).sq]
  · exact fun j _ hj => e _ _ hj.symm
  simp

end Projection

def EmptyOn (P : Op X) (s : Finset X) := ∀ x ∈ s, P * pair x x = 0

structure DiagProj (P : Op X) : Prop extends Projection P where
  num_comm : ∀ s x, Commute P (num s x)

variable {P Q : Op X}

theorem DiagProj.one (X : Type) [Fintype X] : DiagProj (1 : Op X) :=
  ⟨Projection.one _,fun _ _ => Commute.one_left _⟩

theorem DiagProj.pair_comm (p : DiagProj P) (x : X) : Commute P (pair x x) := by
  rw [← num_eq]
  exact (p.num_comm ..).mul_right (p.num_comm ..)

theorem double_proj (x : X) : DiagProj (pair x x) :=
  ⟨⟨pair_t _ _,pair_sq _⟩, fun s y => (num_pair_comm s y x).symm⟩

theorem DiagProj.compl (p : DiagProj P) : DiagProj (1-P) :=
  ⟨p.toProjection.compl,fun s x => (Commute.one_left _).sub_left (p.num_comm s x)⟩

theorem DiagProj.prod (p : DiagProj P) (q : DiagProj Q) (h : Commute P Q) :
    DiagProj (P*Q) :=
  ⟨p.toProjection.prod q.toProjection h,fun s x => (p.num_comm s x).mul_left (q.num_comm s x)⟩

theorem d_b_zero (x : X) : pair x x * b x = 0 := by
  rw [← num_eq,mul_assoc,num_b,mul_zero]

theorem b_d (x : X) : b x * pair x x = b x := by
  rw [← num_eq,← mul_assoc,b_num,b_num]

theorem d_b_comm {x y : X} (h : x ≠ y) : Commute (pair x x) (b y) := by
  rw [← num_eq]
  exact (num_b_ne _ h).mul_left (num_b_ne _ h)

theorem bt_d_zero (x : X) : (b x)ᵀ * pair x x = 0 := by
  have h := congrArg Matrix.transpose (d_b_zero x)
  rwa [transpose_mul,pair_t,transpose_zero] at h

theorem d_bt (x : X) : pair x x * (b x)ᵀ = (b x)ᵀ := by
  have h := congrArg Matrix.transpose (b_d x)
  rwa [transpose_mul,pair_t] at h

theorem DiagProj.single (p : DiagProj P) (x : X) : Projection ((b x)ᵀ * P * b x) := by
  have he : Commute P (b x * (b x)ᵀ) := by
    rw [pair_empty]
    exact ((Commute.one_right _).sub_right ((p.num_comm ..).add_right (p.num_comm ..))).add_right
      (p.pair_comm _)
  constructor
  · rw [transpose_mul,transpose_mul,p.t,transpose_transpose,mul_assoc]
  rw [← mul_assoc,← mul_assoc, mul_assoc _ (b x),mul_assoc (b x)ᵀ P,he.eq, ← mul_assoc,
    ← mul_assoc,show (b x)ᵀ * b x = pair x x by rfl,d_bt,
    mul_assoc (b x)ᵀ P,p.sq]

theorem empty_orthogonal {x y : X} (h : x ≠ y) (e : P * pair y y = 0) :
    ((b x)ᵀ * P * b x) * ((b y)ᵀ * P * b y) = 0 := by
  have he : ((b x)ᵀ * P * b x) * pair y y = 0 := by
    rw [mul_assoc,← (d_b_comm h.symm).eq,← mul_assoc,mul_assoc (b x)ᵀ,e,mul_zero,zero_mul]
  conv_lhs => rhs; lhs; lhs; rw [← d_bt y]
  simp only [← mul_assoc,he,zero_mul]

theorem at_most_one [Fintype α] {A : Op X} (ha : A.IsSymm) (β : ℝ) {f : α → X}
    (hf : Function.Injective f) (p : DiagProj P) (e : ∀ i, P * pair (f i) (f i) = 0) :
    ∑ i, ev A β ((b (f i))ᵀ * P * b (f i)) ≤ 1 := by
  rw [← ev_sum]
  exact (Projection.sum (fun i => p.single (f i))
    (fun i j h => empty_orthogonal (hf.ne h) (e j))).le_one ha β

theorem remove_occupied (s : Finset X) {C : Op X → ℝ} (add : ∀ A B, C (A+B) = C A + C B)
    (pin : ∀ x ∈ s, ∀ P : Op X, DiagProj P → P * b x = 0 → C P ≤ 0) :
    ∃ P : Op X, DiagProj P ∧ EmptyOn P s ∧ C 1 ≤ C P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,DiagProj.one _,by simp [EmptyOn],le_rfl⟩
  | @insert z s hz ih =>
    obtain ⟨P,p,e,h⟩ := ih (fun x hx => pin x (mem_insert_of_mem hx))
    refine ⟨P * (1-pair z z), p.prod (double_proj z).compl
      ((Commute.one_right _).sub_right (p.pair_comm z)),?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · rw [mul_assoc,Matrix.sub_mul,one_mul,pair_sq,sub_self,mul_zero]
      rw [mul_assoc,Matrix.sub_mul,one_mul,(pair_comm z x).eq,Matrix.mul_sub,e x hx,
        ← mul_assoc,e x hx,zero_mul,sub_zero]
    · have he := pin z (mem_insert_self _ _) (P * pair z z)
        (p.prod (double_proj _) (p.pair_comm _)) (by rw [mul_assoc,d_b_zero,mul_zero])
      have hw := add (P * (1-pair z z)) (P * pair z z)
      rw [Matrix.mul_sub,mul_one,sub_add_cancel] at hw
      rw [Matrix.mul_sub,mul_one]
      linarith

end AH
