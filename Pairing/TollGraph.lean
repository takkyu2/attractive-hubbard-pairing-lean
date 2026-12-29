module

public import Pairing.SocketStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An oriented edge for each unordered pair of nearby paths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

structure Tolls (I Y X : Type) where
  W : I → Pick Y → X → ℝ
  range : I → I → ℕ
  symm : ∀ i j, range i j = range j i
  reach : ℕ
  clear : I → I → X → X → Prop
  flip : ∀ i j x y, clear i j x y → clear j i y x
  cost : I → I → X → X → ℝ
  even : ∀ i j x y, cost i j x y = cost j i y x
  nn : ∀ i j x y, 0 ≤ cost i j x y

namespace Tolls
variable (D : Tolls I Y X) {f : I → X} {a b : Pick Y} {x y : X}

def compatible (a b : Pick Y) :=
  a.y ≠ b.y ∧ (a.s = none ∨ b.s = none)

theorem compatible.swap (h : compatible a b) : compatible b a := ⟨h.1.symm,h.2.symm⟩

theorem assigned (r : I ≃ Y) (hw : singly w) (hij : i ≠ j) :
    compatible (line r w i) (line r w j) := by
  refine ⟨r.injective.ne hij,or_iff_not_imp_left.mpr fun h => ?_⟩
  exact of_not_not fun h' => hij (singly.unique hw h h')

def terms (i j : I) (a b : Pick Y) :=
  compatible a b ∧ (∃ x, D.W i a x ≠ 0) ∧ (∃ y, D.W j b y ≠ 0)

def fee (i j : I) (a b : Pick Y) (x y : X) :=
  if compatible a b ∧ D.W i a x ≠ 0 ∧ D.W j b y ≠ 0
    then if D.clear i j x y then Real.exp (-D.cost i j x y) else 0
    else 1

theorem fee_flip (i j : I) (a b : Pick Y) (x y : X) :
    D.fee i j a b x y = D.fee j i b a y x := by
  rw [fee,fee,D.even,show compatible a b ↔ compatible b a from
    ⟨compatible.swap,compatible.swap⟩,show D.clear i j x y ↔ D.clear j i y x from
    ⟨D.flip _ _ _ _,D.flip _ _ _ _⟩]
  simp only [@and_comm (D.W i a x ≠ 0) _]

theorem fee_range (i j : I) (a b : Pick Y) (x y : X) : D.fee i j a b x y ∈ Set.Icc (0:ℝ) 1 := by
  unfold fee
  split_ifs
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (D.nn ..))⟩
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨zero_le_one,le_rfl⟩

theorem fee_full (hm : ¬D.terms i j a b) (x y : X) : D.fee i j a b x y = 1 := by
  apply ite_eq_right
  exact fun h => hm ⟨h.1,⟨x,h.2.1⟩,⟨y,h.2.2⟩⟩

variable [Fintype I]

def index (i : I) := Fintype.equivFin I i

abbrev Edge := {e : I × I // index e.1 < index e.2 ∧ D.range e.1 e.2 ≤ D.reach}

def graph [Fintype Y] : Graph I (Pick Y) X D.Edge where
  left e := e.val.1
  right e := e.val.2
  distinct e he := e.property.1.ne (congrArg index he)
  menu e := univ.filter fun p => D.terms e.val.1 e.val.2 p.1 p.2
  fee e := D.fee e.val.1 e.val.2
  range e := D.fee_range e.val.1 e.val.2
  full _ _ _ x y h := D.fee_full (fun z => h (mem_filter.mpr ⟨mem_univ _,z⟩)) x y

end Tolls
end AH.Fibre.Lane
