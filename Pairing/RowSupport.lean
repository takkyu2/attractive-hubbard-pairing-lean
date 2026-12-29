module

public import Pairing.LocalKMS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sparsity in the physical occupation basis -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open Rotation

variable {X : Type} [Fintype X] {S : Finset X} {A : Op X}

theorem away_t (ha : Away S A) : Away S Aᵀ := by
  intro z hz s
  obtain ⟨h,k⟩ := ha z hz s
  have a := congrArg Matrix.transpose k.eq
  have b := congrArg Matrix.transpose h.eq
  rw [transpose_mul,transpose_mul,transpose_transpose] at a
  rw [transpose_mul,transpose_mul] at b
  exact ⟨a.symm,b.symm⟩

theorem outside_bit (ha : Away S A) {i j : Fock X} (he : A i j ≠ 0)
    {x : X} (hx : x ∉ S) (s : Bool) :
    (if s then i.2 else i.1) x = (if s then j.2 else j.1) x := by
  have h : Commute A (num s x) := (ha _ hx s).2.mul_right (ha _ hx s).1
  have hv := congrArg (fun B : Op X => B i j) h.eq
  simp only [num_diag,mul_diagonal,diagonal_mul] at hv
  cases e : (if s then i.2 else i.1) x <;> cases f : (if s then j.2 else j.1) x <;>
    first | rfl | simp [e,f,he,Ne.symm he] at hv

def project (S : Finset X) (j : Fock X) : Fock S :=
  (fun z => j.1 z,fun z => j.2 z)

theorem row_injection (ha : Away S A) (i : Fock X) :
    Set.InjOn (project S) {j | A i j ≠ 0} := by
  intro j hj k hk e
  apply Prod.ext
  · funext x
    by_cases h : x ∈ S
    · exact congrArg (fun b : Fock S => b.1 ⟨x,h⟩) e
    exact (outside_bit ha hj h false).symm.trans (outside_bit ha hk h false)
  funext x
  by_cases h : x ∈ S
  · exact congrArg (fun b : Fock S => b.2 ⟨x,h⟩) e
  exact (outside_bit ha hj h true).symm.trans (outside_bit ha hk h true)

theorem row_cap (ha : Away S A) (he : ∀ i j, |A i j| ≤ 1) (i : Fock X) :
    ∑ j, |A i j| ≤ (4:ℝ)^S.card := by
  let Q := univ.filter fun j => A i j ≠ 0
  have hj : Set.InjOn (project S) Q := fun _ h _ k =>
    row_injection ha i (mem_filter.mp h).2 (mem_filter.mp k).2
  have hc : Q.card ≤ 4^S.card := by
    rw [← card_image_of_injOn hj]
    apply (card_le_univ _).trans_eq
    simp [Fock,Bits,← mul_pow]
  rw [← sum_subset (subset_univ Q) (fun j _ h => by
    simp only [Q,mem_filter,mem_univ,true_and,not_not] at h; rw [h,abs_zero])]
  refine (sum_le_sum (fun j _ => he i j)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

theorem sparse_cap (ha : Away S A) (he : ∀ i j, |A i j| ≤ 1) :
    Bound A ((4:ℝ)^S.card) :=
  ⟨row_cap ha he,row_cap (away_t ha) (fun i j => he j i)⟩

end AH.Effective
