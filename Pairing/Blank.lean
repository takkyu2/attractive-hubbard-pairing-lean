module

public import Pairing.SparseRows
public import Pairing.ArbitraryProbe
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Reading an arbitrary entry at identity rows -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {n : ℕ} {X : Type} [Fintype X] (x y x' y' : Fin (n+1) → X) (a b : Fin (n+1) → ℝ)

def Agrees := ∀ i, x i = x' i ∧ y i = y' i ∨ a i = 1 ∧ b i = 0

theorem same (h : Agrees x y x' y' a b) :
    system x y a b = system x' y' a b ∧ gates x y a b = gates x' y' a b := by
  constructor
  · ext ⟨i,z⟩ j
    rcases h i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [row,ha,hb]
  funext i
  rcases h i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [gates,gate,ha,hb]

theorem read_open (v w : Fin (n+1)) :
    (system x y a b)⁻¹ (v,x v) (w,y w) = (closed x y a b)⁻¹ * openLine x y a b v w := by
  have he : (system x y a b).det = closed x y a b := (trace_eq_det ..).symm
  by_cases hz : closed x y a b = 0
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [he,hz]; simp),hz]
    simp
  have hm := congrArg (fun M : SqR (Fin (n+1)) => M v w)
    (grid_green x y a b (by rwa [he]))
  change (system x y a b)⁻¹ (v,x v) (w,y w) = green (bareMatrix x y) a b v w at hm
  rw [hm,open_eq a b x y hz,Matrix.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ hz]

theorem read_idle (v w : Fin (n+1)) (hvw : v ≠ w)
    (hv : a v = 1 ∧ b v = 0) (hw : a w = 1 ∧ b w = 0) :
    (system x y a b)⁻¹ (v,x v) (w,y w) =
    -Sweep.probe (gates x y a b) v w (x v) (y w) := by
  have ht : replace (broken x y a b v) w (endpoint x y v w) =
      ordered (fun j => gates x y a b j * Sweep.source v w (x v) (y w) j) := by
    unfold replace
    congr 1
    funext j
    by_cases hj : j = v
    · simp [hj,hvw,gates,gate,hv,Sweep.source,broken]
    by_cases hk : j = w
    · simp [hk,hvw.symm,gates,gate,hw,Sweep.source,endpoint]
    simp [hj,hk,Sweep.source,broken]
  have hs : epsilon v w = -swap v w := by
    rcases lt_or_gt_of_ne hvw with h|h
    · simp [epsilon,swap,h,h.le]
    simp [epsilon,swap,h.not_ge,h.not_gt]
  rw [read_open,openLine,Matrix.of_apply,ite_eq_right hvw,hv.1,one_mul,ht,hs]
  simp only [Sweep.probe,closed,neg_mul,mul_neg]

theorem read_any (v w : Fin (n+1)) (hvw : v ≠ w)
    (hv : a v = 1 ∧ b v = 0) (hw : a w = 1 ∧ b w = 0) (z u : X) :
    (system x y a b)⁻¹ (v,z) (w,u) = -Sweep.probe (gates x y a b) v w z u := by
  let p (i) := if i = v then z else x i
  let q (i) := if i = w then u else y i
  have h : Agrees x y p q a b := by
    intro i
    by_cases hi : i = v
    · exact Or.inr (hi.symm ▸ hv)
    by_cases hj : i = w
    · exact Or.inr (hj.symm ▸ hw)
    exact Or.inl ⟨(ite_eq_right hi).symm,(ite_eq_right hj).symm⟩
  obtain ⟨hs,hg⟩ := same x y p q a b h
  rw [hs,hg]
  simpa only [show p v = z by simp [p],show q w = u by simp [q]]
    using read_idle p q a b v w hvw hv hw

end AH.Wick.Clock
