module

public import Pairing.Wick
import Mathlib.Tactic.Ring

/-! # An ordered pair of field positions at each time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick

variable {n k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (L R : Fin n → GibbsTrace.SqR ι)

def first (i : Fin n) : Fin (n*2) := finProdFinEquiv (i, (0 : Fin 2))
def last (i : Fin n) : Fin (n*2) := finProdFinEquiv (i, (1 : Fin 2))

theorem first_mono : StrictMono (first (n := n)) := by
  intro i j h
  simp only [first,Fin.lt_def,finProdFinEquiv_apply_val]
  omega

theorem last_mono : StrictMono (last (n := n)) := by
  intro i j h
  simp only [last,Fin.lt_def,finProdFinEquiv_apply_val]
  omega

theorem positions (i j : Fin n) : first i ≠ last j := by
  simp [first,last]

theorem earlier (i j : Fin n) : first i < last j ↔ i ≤ j := by
  simp only [first,last,Fin.lt_def,finProdFinEquiv_apply_val,Fin.val_zero,Fin.val_one]
  omega

def interleave (i : Fin (n*2)) :=
  let a := finProdFinEquiv.symm i
  if a.2 = 0 then L a.1 else R a.1

omit [Fintype ι] [DecidableEq ι] in
theorem interleave_first (i : Fin n) : interleave L R (first i) = L i := by
  simp [interleave,first]

omit [Fintype ι] [DecidableEq ι] in
theorem interleave_last (i : Fin n) : interleave L R (last i) = R i := by
  simp [interleave,last]

theorem ordered_pairs (W : Fin (n*2) → GibbsTrace.SqR ι) :
    ordered W = ordered (fun i : Fin n => W (first i) * W (last i)) := by
  rw [ordered,List.ofFn_mul,List.prod_flatten,List.map_ofFn]
  unfold ordered
  congr 2
  funext i
  simp only [Function.comp_apply,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
  congr 2 <;> apply Fin.ext <;>
    simp only [first,last,finProdFinEquiv_apply_val,Fin.val_zero,Fin.val_one,Fin.val_succ] <;> omega

theorem interleave_prod : ordered (interleave L R) = ordered (fun i => L i*R i) := by
  rw [ordered_pairs]
  simp only [interleave_first,interleave_last]

def epsilon (i j : Fin n) : ℝ := if i ≤ j then 1 else -1

theorem sign_sites (i j : Fin n) : swap (first i) (last j) = -epsilon i j := by
  simp only [swap,earlier,epsilon]
  split <;> simp

theorem sign_slots {h : Fin k → Fin n} (hm : StrictMono h) :
    orientation k * switches (first ∘ h) (last ∘ h) = (-1:ℝ)^k := by
  have he : switches (first ∘ h) (last ∘ h) =
      (∏ i : Fin k, (-1:ℝ)^i.val)*(-1:ℝ)^k := by
    rw [switches,prod_comm]
    have hs (j : Fin k) : ∏ i, swap (first (h i)) (last (h j)) =
        (-1:ℝ)^j.val * (-1) := by
      simp only [swap,earlier,hm.le_iff_le,← prod_filter]
      rw [show univ.filter (fun i => i ≤ j) = Iic j by ext i; simp,prod_const,Fin.card_Iic,pow_succ]
    simp only [Function.comp_apply,hs,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have ho (m : ℕ) : ∏ i : Fin m, (-1:ℝ)^i.val = orientation m := by
    induction m with
    | zero => simp [orientation]
    | succ m ih =>
      rw [Fin.prod_univ_castSucc,orientation]
      simp only [Fin.val_castSucc,Fin.val_last,ih,mul_comm]
  rw [he,ho,← mul_assoc,← sq,orientation_sq,one_mul]

end AH.Wick
