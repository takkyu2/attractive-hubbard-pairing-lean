module

public import Pairing.RollPartial
public import Pairing.RollGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Move the costs of frozen neighbours into individual path weights -/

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

structure Background (I A X : Type) where
  fixed : Finset I
  name : I → A
  path : I → X

namespace Background
variable (D : Background I A X) {e : E} {y y' : A} {x x' : X}
  {h : ℝ} {M : ℕ}

def matchesRow (i : I) (y : A) (x : X) :=
  i ∈ D.fixed → D.name i = y ∧ D.path i = x

def agrees (l : I → A) (f : I → X) := ∀ i, D.matchesRow i (l i) (f i)

def free (G : Graph I A X E) (e : E) := G.left e ∉ D.fixed ∧ G.right e ∉ D.fixed

def graph (G : Graph I A X E) : Graph I A X E where
  left := G.left
  right := G.right
  distinct := G.distinct
  menu e := if D.free G e then G.menu e else ∅
  fee e y y' x x' := if D.free G e then G.fee e y y' x x' else 1
  range := by
    intro e y y' x x'
    split
    · exact G.range _ _ _ _ _
    exact ⟨zero_le_one,le_rfl⟩
  full := by
    intro e y y' x x' h
    split
    · rename_i he
      rw [ite_eq_left he] at h
      exact G.full _ _ _ _ _ h
    rfl

def item (G : Graph I A X E) (i : I) (y : A) (x : X) (e : E) :=
  if G.right e ∈ D.fixed then
    if G.left e = i then G.fee e y (D.name (G.right e)) x (D.path (G.right e)) else 1
  else if G.left e ∈ D.fixed ∧ G.right e = i then
    G.fee e (D.name (G.left e)) y (D.path (G.left e)) x else 1

def row (G : Graph I A X E) (W : I → A → X → ℝ) (i : I) (y : A) (x : X) :=
  if D.matchesRow i y x then W i y x * ∏ e, D.item G i y x e else 0

omit [Fintype A] [Fintype X] [Fintype I] [Fintype E]

theorem bounds (G : Graph I A X E) (i : I) (y : A) (x : X) (e : E) :
    D.item G i y x e ∈ Set.Icc (0:ℝ) 1 := by
  unfold item
  split_ifs <;> first | exact G.range _ _ _ _ _ | exact ⟨zero_le_one,le_rfl⟩

theorem remote (he : ¬ G.incident i e) : D.item G i y x e = 1 := by
  simp [item,show G.left e ≠ i from fun h => he (.inl h),
    show G.right e ≠ i from fun h => he (.inr h)]

theorem menu (he : (y,y') ∈ (D.graph G).menu e) : D.free G e ∧ (y,y') ∈ G.menu e := by
  by_cases hh : D.free G e <;> simp_all [graph]

end Background
end AH.Roll
