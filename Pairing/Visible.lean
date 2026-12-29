module

public import Pairing.LocalSlice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! # Sum over all unobserved clocks before taking absolute values -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Census
open GibbsTrace Records

variable {X J I : Type} (e : J ↪ X)

def lift (p : J × Bool) : X × Bool := (e p.1,p.2)

def observe : Mark X → Mark J
  | none => none
  | some p => if h : ∃ q, lift e q = p then some h.choose else none

theorem lift_inj : Function.Injective (lift e) :=
  fun _ _ h => Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun p : X × Bool => p.2) h)

theorem observe_some (p : Mark X) (q : J × Bool) :
    observe e p = some q ↔ p = some (lift e q) := by
  cases p with
  | none => simp [observe]
  | some p =>
    rw [observe,Option.some.injEq]
    split
    · rename_i h
      rw [Option.some.injEq,← (lift_inj e).eq_iff,h.choose_spec]
    rename_i h
    exact iff_of_false (by simp) (fun hz => h ⟨q,hz.symm⟩)

variable [Fintype X] [Fintype I] [Fintype J] [AddCommGroup X]
  (δ : I → X) (t U μ β u : ℝ)

def sealAt (p : X × Bool) := pin p ⊗ₖ pin p

def raw : Mark X → Op X
  | none => Wire.stepM (H δ t U μ) (u*β) - (u*(β*U/2)) • ∑ p, sealAt p
  | some p => (u*(β*U/2)) • sealAt p

def visible (p : Mark J) :=
  ∑ q : Mark X, if observe e q = p then raw δ t U μ β u q else 0

theorem total_raw : ∑ q, raw δ t U μ β u q = Wire.stepM (H δ t U μ) (u*β) := by
  rw [Fintype.sum_option]
  simp only [raw,← Finset.smul_sum,sub_add_cancel]

omit [Fintype J] in
theorem visible_pin (p : J × Bool) :
    visible e δ t U μ β u (some p) = (u*(β*U/2)) • sealAt (lift e p) := by
  simp only [visible,observe_some,sum_ite_eq',mem_univ,ite_true]
  rfl

theorem visible_none :
    visible e δ t U μ β u none =
      Wire.stepM (H δ t U μ) (u*β) - (u*(β*U/2)) • ∑ p : J × Bool, sealAt (lift e p) := by
  have he : ∑ p, visible e δ t U μ β u p = Wire.stepM (H δ t U μ) (u*β) := by
    rw [← total_raw]
    unfold visible
    rw [sum_comm]
    simp
  rw [Fintype.sum_option] at he
  simp only [visible_pin,← Finset.smul_sum] at he
  exact eq_sub_of_add_eq he

end AH.Census
