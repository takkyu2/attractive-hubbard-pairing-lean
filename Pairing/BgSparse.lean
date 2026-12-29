module

public import Pairing.BgRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unnormalized losses at a prescribed neighbour and the support of the remaining menu -/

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

namespace Background
variable (D : Background I A X) {e : E} {y y' : A} {x x' : X}
  {h : ℝ} {M : ℕ}

def Sparse (G : Graph I A X E) (W : I → A → X → ℝ) (t : A → ℝ) :=
  ∀ e y y', (y,y') ∈ G.menu e →
    (∀ x', (∑ x, if G.fee e y y' x x' ≠ 1 then W (G.left e) y x else 0) ≤ t y) ∧
    (∀ x, (∑ x', if G.fee e y y' x x' ≠ 1 then W (G.right e) y' x' else 0) ≤ t y')

variable {t : A → ℝ}

omit [Fintype I] [Fintype E] [Fintype A]

theorem Sparse.left (hs : Sparse G W t) (ht : 0 ≤ t y) (e : E) (y' : A) (x' : X) :
    (∑ x, if G.fee e y y' x x' ≠ 1 then W (G.left e) y x else 0) ≤ t y := by
  by_cases hh : (y,y') ∈ G.menu e
  · exact (hs _ _ _ hh).1 _
  have he (x : X) := G.full e y y' x x' hh
  simpa only [he,ne_eq,not_true_eq_false,ite_false,sum_const_zero] using ht

theorem Sparse.right (hs : Sparse G W t) (ht : 0 ≤ t y') (e : E) (y : A) (x : X) :
    (∑ x', if G.fee e y y' x x' ≠ 1 then W (G.right e) y' x' else 0) ≤ t y' := by
  by_cases hh : (y,y') ∈ G.menu e
  · exact (hs _ _ _ hh).2 _
  have he (x' : X) := G.full e y y' x x' hh
  simpa only [he,ne_eq,not_true_eq_false,ite_false,sum_const_zero] using ht

theorem loss (hs : Sparse G W t) (ht : 0 ≤ t y) (i : I) (e : E) :
    (∑ x, if D.item G i y x e ≠ 1 then W i y x else 0) ≤ t y := by
  by_cases hr : G.right e ∈ D.fixed
  · by_cases hi : G.left e = i
    · subst i
      simp only [item,hr,ite_true]
      exact hs.left ht _ _ _
    simpa [item,hr,hi] using ht
  by_cases hi : G.left e ∈ D.fixed ∧ G.right e = i
  · simp only [item,hr,ite_false,ite_eq_left hi]
    rw [← hi.2]
    exact hs.right ht _ _ _
  simpa [item,hr,hi] using ht

end Background
end AH.Roll
