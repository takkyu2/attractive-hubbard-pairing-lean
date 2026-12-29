module

public import Pairing.ForcedRows
public import Pairing.GatePure
import Mathlib.Tactic.Ring

/-! # Identifying a row replacement with pair fields at distinct ticks -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {X : Type} [Fintype X] {n k : ℕ}
  {v w : Fin k → Fin (n+1)} {x y : Fin k → X}
  {F : Fin (n+1) → Single X}
  (a b : Fin (n+1) → X) (c d : Fin (n+1) → ℝ)


def cutAt (w : Fin k → Fin (n+1)) (y : Fin k → X) := fun j => (w j,y j)

omit [Fintype X] in
theorem cut_inj (hw : StrictMono w) (y : Fin k → X) :
    Function.Injective (cutAt w y) := fun _ _ e => hw.injective (congrArg Prod.fst e)

local notation "M" => system a b c d
local notation "P" => gates a b c d

theorem regular_cuts (hv : StrictMono v) (hw : StrictMono w)
    (hd : ∀ i j, v i ≠ w j)
    (hf : ∀ i, F (v i) = (f (x i))ᵀ) (hg : ∀ j, F (w j) = f (y j))
    (he : ∀ i ∈ slots v ∪ slots w, c i = 1 ∧ d i = 0) (hm : (M).det ≠ 0) :
    (force M (cutAt w y) (cutAt v x)).det^2 =
      amplitude P F (slots v ∪ slots w) ^ 2 := by
  have hz : amplitude P F ∅ = (M).det := by
    rw [Sweep.probe_empty]
    exact trace_eq_det ..
  have hn := minor P F (fun _ => gate_pure ..) hv hw hd
    (fun i => ⟨x i,hf i⟩) (fun j => ⟨y j,hg j⟩) (hz ▸ hm)
  have hr : ((M)⁻¹).submatrix (cutAt v x) (cutAt w y) =
      -Sweep.probesMatrix P v w x y := by
    ext i j
    exact read_any a b c d _ _ (hd i j)
      (he _ (mem_union_left _ (slot_mem v i)))
      (he _ (mem_union_right _ (slot_mem w j))) _ _
  rw [Sweep.probe_eq _ _ _ x y hf hg,hz,div_eq_iff hm] at hn
  rw [force_det hm (cut_inj hw y),hr,Matrix.det_neg,hn]
  have hs : (orientation k * switches v w)^2 = 1 := by
    rw [mul_pow,orientation_sq,switch_sq,one_mul]
  rw [mul_pow,mul_pow,mul_pow,mul_pow,hs,one_mul,← pow_mul,mul_comm _ (2:ℕ),
    pow_mul,neg_sq,one_pow,one_pow,one_mul,mul_comm]

end AH.Wick.Clock
