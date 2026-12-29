module

public import Pairing.Returns
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Ordered two-hop returns are the entire nondiagonal trace correction -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {α σ : Type} [Fintype α] [LinearOrder α] [DecidableEq σ]
  (S : Finset α) (x y : α → σ) (u : σ → Bool) (w : α → ℝ)

def line (i j : α) : ℝ :=
  if x i = y j then (if i ≤ j then 1 else 0) - (if u (x i) then 0 else 1) else 0

def hold (i : α) : ℝ :=
  if i ∈ S ∧ x i = y i ∧ u (x i) = true then w i else 0

def reverseCost (i j : α) : ℝ :=
  if i ∈ S ∧ j ∈ S ∧ i < j ∧ x i = y j ∧ x j = y i ∧
    u (x i) = true ∧ u (x j) = false then w i * w j else 0

variable (K : SqR α) (h : ∀ i ∈ S, ∀ j ∈ S, K i j = line x y u i j)

omit [Fintype α] in
include h in
theorem line_le (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ S) : |K i j| ≤ 1 := by
  rw [h i hi j hj,line]
  split_ifs <;> norm_num

include h in
theorem neutral_diag (i : α) : neutral S K w i i = hold S x y u w i := by
  rw [neutral,Rows.prune_entry,Matrix.mul_diagonal,hold]
  by_cases hi : i ∈ S
  · rw [h i hi i hi,line]
    cases hu : u (x i) <;> by_cases he : x i = y i <;> simp [hi,he]
  simp [hi]

include h in
theorem ordered_pair (i j : α) (hi : i < j) :
    neutral S K w i j * neutral S K w j i = -reverseCost S x y u w i j := by
  simp only [neutral,Rows.prune_entry,Matrix.mul_diagonal,reverseCost]
  by_cases hs : i ∈ S ∧ j ∈ S
  · obtain ⟨ha,hb⟩ := hs
    rw [h i ha j hb,h j hb i ha,line,line]
    by_cases he : x i = y j
    · by_cases hf : x j = y i
      · cases hx : u (x i) <;> cases hy : u (x j) <;> simp [ha,hb,hi,hi.le,hi.not_ge,he,hf,mul_comm]
      simp [ha,hb,hf]
    simp [ha,hb,he]
  by_cases ha : i ∈ S
  · have hb : j ∉ S := fun hj => hs ⟨ha,hj⟩
    simp [hb]
  simp [ha]

include h in
theorem reverse_formula (i j : α) :
    neutral S K w i j * neutral S K w j i =
    (if i = j then hold S x y u w i ^ 2 else 0) -
    reverseCost S x y u w i j - reverseCost S x y u w j i := by
  rcases lt_trichotomy i j with he|he|he
  · rw [ordered_pair S x y u w K h _ _ he,ite_eq_right he.ne,
      show reverseCost S x y u w j i = 0 by simp [reverseCost,he.not_gt]]
    ring
  · subst j
    simp [neutral_diag S x y u w K h,reverseCost,pow_two]
  rw [mul_comm,ordered_pair S x y u w K h _ _ he,ite_eq_right he.ne',
    show reverseCost S x y u w i j = 0 by simp [reverseCost,he.not_gt]]
  ring

def terms :=
  (∑ i, (hold S x y u w i - hold S x y u w i ^ 2 / 2)) +
    ∑ i, ∑ j, reverseCost S x y u w i j

include h in
theorem backtrack :
    (neutral S K w).trace - (neutral S K w * neutral S K w).trace / 2 =
    terms S x y u w := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,neutral_diag S x y u w K h,
    reverse_formula S x y u w K h,terms,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← sum_div]
  rw [sum_comm (f := fun i j => reverseCost S x y u w j i)]
  ring

end AH.Wick.Clock
