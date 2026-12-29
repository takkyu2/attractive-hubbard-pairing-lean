module

public import Pairing.Excess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Recording a product for a set of occupied seeds in any order -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Excess
open Heat.Motion

variable {Ω X : Type} {W : Ω → ℝ} {D E : Finset Ω} {a t γ : ℝ}
  {f : X → Ω → ℝ} {p : X → ℝ} {U : Finset X}

def listed (W : Ω → ℝ) (D : Finset Ω) (f : X → Ω → ℝ) {ι : Type} [Fintype ι] (o : ι → X) :=
  ∑ ω ∈ D, (∏ i, f (o i) ω) * W ω

theorem set_of_list (h : ∀ (k : ℕ) (o : Fin k ↪ X), (∀ i, o i ∈ U) →
    listed W D f o ≤ a * ∏ j, p (o j)) :
    ∀ V ⊆ U, term W D f V ≤ a * ∏ i ∈ V, p i := by
  intro V hv
  let e := (Fintype.equivFin V).symm
  let o := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))
  have he (g : X → ℝ) : ∏ j, g (o j) = ∏ i ∈ V, g i := by
    rw [← prod_attach V g]
    exact Equiv.prod_comp e (fun v => g v.val)
  have hh := h _ o (fun j => hv (e j).2)
  rw [he,listed] at hh
  exact le_trans (le_of_eq (sum_congr rfl fun ω _ =>
    congrArg (· * W ω) (he (fun i => f i ω)).symm)) hh

theorem listed_of_earnings {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype Ω]
    {ι : Type} [Fintype ι] {o : ι → X} (G : A → B → C → Ω → Prop) (P : A → B → C → ℝ)
    (hw : ∀ ω, 0 ≤ W ω) (hP : ∀ x y j, 0 ≤ P x y j)
    (h : ∀ ω ∈ D, (∀ i, f (o i) ω ≠ 0) →
      ∃ x y j, G x y j ω ∧ (∏ i, f (o i) ω) ≤ P x y j) :
    listed W D f o ≤ ∑ x, ∑ y, ∑ ω, (∑ j, if G x y j ω then P x y j else 0) * W ω := by
  let pay (ω : Ω) (x : A) (y : B) := ∑ j, if G x y j ω then P x y j else 0
  have hp (ω x y) : 0 ≤ pay ω x y := sum_nonneg fun _ _ => by split; exact hP ..; exact le_rfl
  have hh (ω) (hω : ω ∈ D) : (∏ i, f (o i) ω) ≤ ∑ x, ∑ y, pay ω x y := by
    by_cases he : ∀ i, f (o i) ω ≠ 0
    · obtain ⟨x,y,j,hj,hj'⟩ := h ω hω he
      apply le_trans _ (single_le_sum (f := fun x => ∑ y, pay ω x y)
        (fun _ _ => sum_nonneg fun _ _ => hp ..) (mem_univ x))
      apply le_trans _ (single_le_sum (f := pay ω x) (fun _ _ => hp ..) (mem_univ y))
      exact hj'.trans ((ite_eq_left hj).ge.trans (single_le_sum
        (f := fun j => if G x y j ω then P x y j else 0)
        (fun _ _ => by split; exact hP ..; exact le_rfl) (mem_univ j)))
    obtain ⟨i,hi⟩ := not_forall.mp he
    rw [prod_eq_zero (mem_univ i) (not_not.mp hi)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp ..
  apply (sum_le_sum fun ω hω => mul_le_mul_of_nonneg_right (hh ω hω) (hw ω)).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun ω _ _ => mul_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp ..) (hw ω))).trans_eq
  simp only [pay,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end AH.Census.Group.Excess
