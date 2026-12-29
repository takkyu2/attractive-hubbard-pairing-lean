module

public import Pairing.SlabWitness
public import Pairing.AnyTick
import Mathlib.Tactic.Ring

/-! # A projective test on one time slice of the signed expansion -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Wire

open Filter Topology
open scoped Kronecker Matrix.Norms.Operator

variable {ι α σ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  {n m : ℕ} (a : Coord n)

def clip (P : ι → Prop) (T : Coord n → SqR ι) : ℝ :=
  ∑ s : Coord n → ι, if P (s a) then ∏ k, T k (s (k-1)) (s k) else 0

def proj (P : ι → Prop) : SqR ι := diagonal fun x => if P x then 1 else 0

theorem whole (P : ι → Prop) (T : Coord n → SqR ι) :
    clip a P T + clip a (fun x => ¬P x) T = (cycleProd T).trace := by
  rw [clip,clip,← sum_add_distrib,cycle_trace]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : P (s a) <;> simp [h]

theorem clip_trace (P : ι → Prop) (T : Coord n → SqR ι) :
    clip a P T =
      (cycleProd (fun k => T k * if k = a then proj P else 1)).trace := by
  rw [clip,cycle_trace]
  apply sum_congr rfl
  intro s _
  have he k : (T k * if k = a then proj P else 1) (s (k-1)) (s k) =
      T k (s (k-1)) (s k) * (if k = a then (if P (s a) then (1:ℝ) else 0) else 1) := by
    by_cases h : k = a
    · subst k; simp [proj,mul_diagonal]
    simp [h]
  simp only [he,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
  by_cases h : P (s a) <;> simp [h]

omit [Fintype α] in
theorem clip_word (T : α → SqR ι) (P : ι → Prop) (R : Fin (side n) → α) :
    clip a P (T ∘ R ∘ (zIndex n).symm) =
    (atWord (fun _ => T) (R ∘ toLast ((zIndex n).symm a)) * proj P).trace := by
  obtain ⟨b,rfl⟩ := (zIndex n).surjective a
  rw [clip_trace,cycleProd]
  simp only [Function.comp_def,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  exact rotate_field (T ∘ R) b (proj P)

def duplex (P : ι → Prop) : ι × ι → Prop := fun x => P x.1 ∧ P x.2

omit [DecidableEq ι] in
theorem clip_kron (P : ι → Prop) (A : Coord n → SqR ι) (p : Coord n → ℝ) :
    clip a (duplex P) (fun k => p k • (A k ⊗ₖ A k)) =
      (∏ k, p k) * (clip a P A)^2 := by
  simp only [clip,pow_two]
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Coord n) (fun _ => ι) (fun _ => ι)).symm,
    Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases hf : P (f a) <;> by_cases hg : P (g a) <;>
    simp [duplex,hf,hg,Matrix.smul_apply,prod_mul_distrib]

end AH.Census.Face
