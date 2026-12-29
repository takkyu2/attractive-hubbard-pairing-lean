module

public import Pairing.RollRestrict
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The interaction potential needs no derivative estimates on impossible paths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Roll
open Function

variable {I A X E : Type} [Fintype I] [Fintype A] [Fintype X] [Fintype E]
  {a : I × I → ℝ} {U : Finset I → ℝ} {S R T : Finset I}
  {i j : I} {W : I → A → X → ℝ} {G : Graph I A X E}
  {V : (I → A) → (I → X) → Finset I → ℝ}
  {l : I → A} {f : I → X}

def active (W : I → A → X → ℝ) (l : I → A) (f : I → X) :=
  univ.filter fun i => W i (l i) (f i) ≠ 0

def supported (W : I → A → X → ℝ)
    (V : (I → A) → (I → X) → Finset I → ℝ) (l : I → A) (f : I → X) :=
  restrict (V l f) (active W l f)

omit [Fintype A] [Fintype X] in
theorem supported_local (h : Graph.localTo V) : Graph.localTo (supported W V) := by
  intro l l' f f' S hs
  have he : S ∩ active W l f = S ∩ active W l' f' := by
    ext i
    simp only [mem_inter,active,mem_filter,mem_univ,true_and]
    by_cases hi : i ∈ S
    · rw [(hs i hi).1,(hs i hi).2]
    simp [hi]
  unfold supported restrict
  rw [he]
  exact h _ _ _ _ _ fun i hi => hs _ (mem_inter.mp hi).1

omit [Fintype A] [Fintype X] in
theorem on_face (hh : ∀ f, G.factor l f ≠ 0 → BoundedOn a (V l f) (active W l f)) :
    G.controlled a (supported W V) l :=
  fun f hf => (hh f hf).extend

omit [Fintype A] [Fintype X] in
theorem supported_full (hw : ∀ i, W i (l i) (f i) ≠ 0) :
    supported W V l f = V l f := by
  have ha : active W l f = univ := eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _,hw _⟩
  funext S
  simp only [supported,restrict,ha,inter_univ]

end AH.Roll
