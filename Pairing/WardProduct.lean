module

public import Pairing.Graded
import Mathlib.Tactic.Linarith

/-! # Unnormalized Wick recursion for arbitrary background matrices -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Wick
open GibbsTrace

variable {n : ℕ} {X : Type} [Fintype X] (P F : Fin n → Single X)
  (L R S : Finset (Fin n))

def field (F : Fin n → Single X) (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then F i else (1 : Single X)

def amplitude (S : Finset (Fin n)) := (ordered (fun i => P i * field F S i)).trace

def pairWord (i : Fin n) := (P i * field F L i) ⊗ₖ (P i * field F R i)

theorem pairProduct : (ordered (pairWord P F L R)).trace = amplitude P F L * amplitude P F R := by
  unfold pairWord
  rw [ordered_kron,trace_kronecker]
  rfl

theorem change_at {i : Fin n} {D : Op X} {L' R' : Finset (Fin n)}
    (hd : D = pairWord P F L' R' i)
    (hl : ∀ j, j ≠ i → (j ∈ L ↔ j ∈ L')) (hr : ∀ j, j ≠ i → (j ∈ R ↔ j ∈ R')) :
    (replace (pairWord P F L R) i D).trace = amplitude P F L' * amplitude P F R' := by
  rw [← pairProduct,replace]
  congr 2
  funext j
  by_cases e : j = i
  · subst j; exact (ite_eq_left rfl).trans hd
  simp only [ite_eq_right e,pairWord,field,hl j e,hr j e]

def grade (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then -1 else 1

theorem grade_total : ∏ i, grade S i = (-1:ℝ)^S.card := by
  simp only [grade,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

theorem crossing {G A B : Single X} (hp : Pure G) :
    copier X * ((G*A) ⊗ₖ (G*B)) + ((G*A) ⊗ₖ (G*B)) * copier X =
      (G ⊗ₖ G) * (copier X * (A ⊗ₖ B) + (A ⊗ₖ B) * copier X) := by
  rw [mul_kronecker_mul,Matrix.mul_add,← mul_assoc (G ⊗ₖ G) (copier X),
    ← Commute.eq hp,mul_assoc,mul_assoc]

def emission (i : Fin n) :=
  copier X * pairWord P F L R i - grade (L ∪ R) i • (pairWord P F L R i * copier X)

theorem idle (i : Fin n) (h : Pure (P i)) (hl : i ∉ L) (hr : i ∉ R) :
    emission P F L R i = 0 := by
  simp only [emission,grade,mem_union,hl,hr,or_self,pairWord,field,ite_false,
    one_smul,mul_one]
  exact sub_eq_zero.mpr (Commute.eq h)

theorem produce (i : Fin n) (h : Pure (P i)) (hl : i ∈ L) (hr : i ∉ R)
    {x : X} (hf : F i = (f x)ᵀ) :
    emission P F L R i = pairWord P F (L.erase i) (insert i R) i := by
  simp only [emission,grade,mem_union,hl,hr,true_or,pairWord,field,notMem_erase,mem_insert_self,
    ite_true,ite_false,neg_smul,one_smul,sub_neg_eq_add,hf]
  rw [crossing h]
  have he := shift_Lt x
  change copier X * ((f x)ᵀ ⊗ₖ 1) + ((f x)ᵀ ⊗ₖ 1) * copier X =
      (1:Single X) ⊗ₖ (f x)ᵀ at he
  rw [he,← mul_kronecker_mul]

theorem skip (i : Fin n) (h : Pure (P i)) (hl : i ∉ L) (hr : i ∈ R)
    {x : X} (hf : F i = (f x)ᵀ) : emission P F L R i = 0 := by
  simp only [emission,grade,mem_union,hl,hr,or_true,pairWord,field,
    ite_true,ite_false,neg_smul,one_smul,sub_neg_eq_add,hf]
  rw [crossing h]
  have he := shift_Rt x
  change copier X * (1 ⊗ₖ (f x)ᵀ) + (1 ⊗ₖ (f x)ᵀ) * copier X = 0 at he
  rw [he,mul_zero]

theorem consume (i : Fin n) (h : Pure (P i)) (hl : i ∉ L) (hr : i ∈ R)
    {x : X} (hf : F i = f x) :
    emission P F L R i = pairWord P F (insert i L) (R.erase i) i := by
  simp only [emission,grade,mem_union,hl,hr,or_true,pairWord,field,notMem_erase,mem_insert_self,
    ite_true,ite_false,neg_smul,one_smul,sub_neg_eq_add,hf]
  rw [crossing h]
  have he := shift_R x
  change copier X * (1 ⊗ₖ f x) + (1 ⊗ₖ f x) * copier X =
      f x ⊗ₖ (1 : Single X) at he
  rw [he,← mul_kronecker_mul]

def Creates (F : Fin n → Single X) (i : Fin n) := ∃ x, F i = (f x)ᵀ
def Destroys (F : Fin n → Single X) (i : Fin n) := ∃ x, F i = f x

theorem contraction (a : Fin n) (C D : Finset (Fin n)) (hp : ∀ i, Pure (P i))
    (ha : a ∉ C ∪ D) (hc : Creates F a) (he : ∀ i ∈ C, Creates F i)
    (hd : ∀ i ∈ D, Destroys F i) (hs : (∏ i, grade (insert a (C ∪ D)) i) = 1) :
    before (grade (insert a (C ∪ D))) a * (amplitude P F ∅ * amplitude P F (insert a (C ∪ D))) +
    ∑ i ∈ D, before (grade (insert a (C ∪ D))) i *
      (amplitude P F {i,a} * amplitude P F ((C ∪ D).erase i)) = 0 := by
  let R := C ∪ D
  let L : Finset (Fin n) := {a}
  let E := grade (L ∪ R)
  let j i := (replace (pairWord P F L R) i (emission P F L R i)).trace
  have heq : L ∪ R = insert a (C ∪ D) := singleton_union ..
  have hu : ∑ i, before E i * j i = 0 :=
    cycle_rule (copier X) (pairWord P F L R) E (by unfold E; rwa [heq])
  have haD : a ∉ D := fun h => ha (mem_union_right _ h)
  rw [← sum_subset (subset_univ (insert a D)),sum_insert haD] at hu
  · have hj : j a = amplitude P F ∅ * amplitude P F (insert a R) := by
      obtain ⟨x,hx⟩ := hc
      apply change_at
      · simpa only [L,erase_singleton] using produce P F L R a (hp a) (mem_singleton_self _) ha hx
      · intro i hi; simp [L,hi]
      · intro i hi; simp [hi]
    rw [hj] at hu
    rw [← hu]
    simp only [E,heq,R]
    congr 1
    apply sum_congr rfl
    intro i hi
    obtain ⟨x,hx⟩ := hd i hi
    have hia : i ≠ a := ne_of_mem_of_not_mem hi haD
    congr 1
    symm
    apply change_at
    · exact consume P F L R i (hp i) (by simpa [L] using hia) (mem_union_right _ hi) hx
    · intro k hk; simp [L,hk]
    intro k hk; simp [R,hk]
  intro i _ hi
  have hi' := not_or.mp (mt mem_insert.mpr hi)
  have hiL : i ∉ L := by simpa [L] using hi'.1
  have h₀ : emission P F L R i = 0 := by
    by_cases h : i ∈ C
    · obtain ⟨x,hx⟩ := he i h
      exact skip P F L R i (hp i) hiL (mem_union_left _ h) hx
    exact idle P F L R i (hp i) hiL (by simp [R,h,hi'.2])
  simp [j,h₀,replace_zero]

end AH.Wick
