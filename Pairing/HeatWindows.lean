module

public import Pairing.HeatDecay
import Mathlib.Tactic.Ring

/-! # Exact change of variables for two tested windows and two free end intervals -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate


variable {X I A B C M N : Type} [AddCommGroup X] {δ : I → X} {n : ℕ}
  {D : B → Bin n} {τ : ℝ}

abbrev Windows (M N A C B : Type) := ((M ⊕ N) ⊕ (A ⊕ C)) ≃ B

namespace Windows

variable (e : Windows M N A C B)

def first (m : M) := e (.inl (.inl m))
def second (n : N) := e (.inl (.inr n))
def early (a : A) := e (.inr (.inl a))
def late (c : C) := e (.inr (.inr c))

def stitch (I : Type) :
    (Word M I × Word N I) × (Word A I × Word C I) ≃ Word B I :=
  ((Equiv.prodCongr (Equiv.sumArrowEquivProdArrow M N _).symm
    (Equiv.sumArrowEquivProdArrow A C _).symm).trans
    (Equiv.sumArrowEquivProdArrow (M ⊕ N) (A ⊕ C) _).symm).trans
      (e.arrowCongr (Equiv.refl _))

variable [Fintype M] [Fintype N] [Fintype A] [Fintype C] [Fintype B]

theorem sum_split [Fintype I] (F : Word B I → ℝ) :
    (∑ s, F s) = ∑ m, ∑ n, ∑ a, ∑ c, F (stitch e I ((m,n),(a,c))) := by
  rw [← Equiv.sum_comp (stitch e I)]
  simp only [Fintype.sum_prod_type]

theorem four_dest (s : Word B I) :
    dest δ s = dest δ (s ∘ first e) + dest δ (s ∘ second e) +
      (dest δ (s ∘ early e) + dest δ (s ∘ late e)) := by
  unfold dest
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type]
  rfl

variable [Fintype I]

theorem four_run (s : Word B I) (u : B → ℝ) (ξ : I → ℝ) :
    run u ξ s = run (u ∘ first e) ξ (s ∘ first e) * run (u ∘ second e) ξ (s ∘ second e) *
      (run (u ∘ early e) ξ (s ∘ early e) * run (u ∘ late e) ξ (s ∘ late e)) := by
  unfold run
  rw [← Equiv.prod_comp e]
  simp only [Fintype.prod_sum_type]
  rfl

omit [Fintype M] [Fintype N] [Fintype A] [Fintype C] [Fintype B] [Fintype I] in
theorem stitch_words (m : Word M I) (n : Word N I) (a : Word A I) (c : Word C I) :
    let s := stitch e I ((m,n),(a,c))
    s ∘ first e = m ∧ s ∘ second e = n ∧ s ∘ early e = a ∧ s ∘ late e = c := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> funext j <;>
    simp [stitch,first,second,early,late,Equiv.arrowCongr_apply]

end Windows

variable [Fintype I] [Fintype B]

def ticks (D : B → Bin n) (τ : ℝ) (b : B) := duration (D b).indices τ

theorem word_as_run (s : Word B I) :
    wordMass D τ s = run (ticks D τ) (0 : I → ℝ) s := by
  have e (v : Option (Dir I)) : direction (0 : I → ℝ) v = 0 := by
    rcases v with _|⟨i,b⟩
    · rfl
    simp [direction,AH.offset]
  simp only [run,tilt,e,Real.exp_zero,mul_one,ticks,wordMass]

end AH.Census.Group.Heat
