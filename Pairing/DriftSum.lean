module

public import Pairing.Backtrack
import Mathlib.Tactic.Ring

/-! # Summation of the drift by pairs of quiet tiles -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wick.Clock

variable {σ α : Type} [Fintype α] [LinearOrder α] [DecidableEq σ]
  (S : Finset α) (x y : α → σ) (u : σ → Bool) (w : α → ℝ)

def channel (s d : σ) := S.filter fun i => y i = s ∧ x i = d
def bias (w : ℝ) := w - w^2/2
def stayBill (s : σ) :=
  if u s then ∑ i ∈ channel S x y s s, bias (w i) else 0
def returns (s d : σ) :=
  if u d = true ∧ u s = false then
    ∑ i ∈ channel S x y s d, ∑ j ∈ channel S x y d s, if i < j then w i * w j else 0
  else 0

def diagAt (s : σ) (i : α) :=
  if u s = true ∧ i ∈ S ∧ x i = s ∧ y i = s then bias (w i) else 0

def pairAt (s d : σ) (i j : α) :=
  if u d = true ∧ u s = false ∧ i ∈ S ∧ j ∈ S ∧ i < j ∧
    y i = s ∧ x i = d ∧ x j = s ∧ y j = d then w i * w j else 0

omit [Fintype α] in
theorem diag_eq (s : σ) (i : α) :
    diagAt S x y u w s i =
      if y i = s then bias (hold S x y u w i) else 0 := by
  rw [diagAt,hold]
  by_cases he : y i = s
  · by_cases hf : x i = s
    · by_cases hi : i ∈ S <;> cases hu : u s <;> simp [he,hf,hi,hu,bias]
    simp [he,hf,bias]
  simp [he]

omit [Fintype α] in
theorem pair_eq (s d : σ) (i j : α) :
    pairAt S x y u w s d i j =
      if y i = s ∧ x i = d then reverseCost S x y u w i j else 0 := by
  rw [pairAt,reverseCost]
  by_cases he : y i = s ∧ x i = d
  · rw [ite_eq_left he,he.1,he.2]
    by_cases hh : x j = s
    case neg => simp [hh]
    rw [hh]
    congr 1
    apply propext
    simp only [true_and,eq_comm (a := y j)]
    tauto
  rw [ite_eq_right he,ite_eq_right]
  tauto

variable [Fintype σ]

theorem diag_sum :
    ∑ s, stayBill S x y u w s = ∑ i, bias (hold S x y u w i) := by
  have hh (s : σ) : stayBill S x y u w s = ∑ i, diagAt S x y u w s i := by
    have hs' : S = univ.filter fun i => i ∈ S := by ext; simp
    rw [stayBill,channel]
    conv_lhs => rw [hs']
    simp only [sum_filter]
    cases hs : u s <;> simp [diagAt,hs,← ite_and,and_comm,and_assoc]
  simp_rw [hh,diag_eq]
  rw [sum_comm]
  simp

theorem pair_sum :
    ∑ s, ∑ d, returns S x y u w s d = ∑ i, ∑ j, reverseCost S x y u w i j := by
  have hh (s d : σ) : returns S x y u w s d =
      ∑ i, ∑ j, pairAt S x y u w s d i j := by
    have hs' : S = univ.filter fun i => i ∈ S := by ext; simp
    rw [returns,channel,channel]
    conv_lhs => rw [hs']
    simp only [sum_filter]
    simp only [ite_sum_zero,pairAt,← ite_and,and_comm,and_left_comm,and_assoc]
  simp_rw [hh,pair_eq]
  conv_lhs =>
    arg 2
    ext s
    rw [sum_comm]
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  simp only [ite_and,← ite_sum_zero,sum_ite_eq,mem_univ,ite_true]

theorem by_channel :
    terms S x y u w = (∑ s, stayBill S x y u w s) + ∑ s, ∑ d, returns S x y u w s d := by
  rw [diag_sum,pair_sum]
  rfl

end AH.Wick.Clock
