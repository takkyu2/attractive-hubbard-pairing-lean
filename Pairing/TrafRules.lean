module

public import Pairing.TrafGrade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Path choice from two traffic records and clock data -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

variable {Ω : Type} {g : Spectral.Grid δ L}
local notation "k₈" => gapRadius I m σ
local notation "R₀" => Route X I A A'

def accepts (A : B → Bin n) (δ : I → X) (u : B → ℝ) (T : Traffic B X) (a : Dial n X J)
    (m : ℕ) (σ D H η : ℝ) (x : X) (w : Word B I) :=
  solo (regime I m σ) (first A) u ((runway I m σ)^2) ((m:ℝ)^2 * runway I m σ) σ H D w ∧
    T.allowed δ (first A) x w ∧ Accurate a A δ u η x w

structure Rules (g : Spectral.Grid δ L) (A : B → Bin n) (A' : C → Bin n) (ι Y J J' Ω : Type) where
  x : ι → X
  y : Y → X
  mid : Bool → X
  u : B → ℝ
  u' : C → ℝ
  early : Traffic B X
  late : Traffic C X
  ν : ℝ
  time : ∀ b, 0 ≤ u b
  time' : ∀ b, 0 ≤ u' b
  a : ι → Pick Y → Dial n X J
  a' : ι → Pick Y → Dial n X J'
  board : Table.Cells ι Y Ω
  dist : Ω → Ω → ℕ
  metric : Veil.Measure dist
  reach : ℕ

namespace Rules
variable (R : Rules g A A' ι Y J J' Ω)

def pass (m : ℕ) (σ D H η : ℝ) (i : ι) (l : Pick Y) (v : R₀) :=
  R.board.permit i l ∧
    accepts A δ R.u R.early (R.a i l) m σ D H η (R.x i) v.1.2.2.1 ∧
    accepts A' δ R.u' R.late (R.a' i l) m σ D H η v.1.2.1 v.1.2.2.2 ∧
    (l.s = none → ∀ b, gapRadius I m σ < mileage g (v.1.1 - R.mid b))

def table (m : ℕ) (σ D H η : ℝ) : Table δ A A' ι Y J J' where
  x := R.x
  y := R.y
  mid := R.mid
  u := R.u
  u' := R.u'
  z := R.early.field (first A)
  z' := R.late.field (first A')
  ν := R.ν
  phys := ⟨R.time,R.time',R.early.field_nn _,R.late.field_nn _⟩
  a := R.a
  a' := R.a'
  keep := R.pass m σ D H η
  range i j := R.dist (R.board.origin i) (R.board.origin j)
  symm _ _ := R.metric.symm _ _
  reach := R.reach

omit [Fintype X] in
theorem checks (hx : ∀ i j, i ≠ j → k₈ < mileage g (R.x j - R.x i))
    (hy : ∀ a b, a ≠ b → k₈ < mileage g (R.y b - R.y a)) :
    (R.table m σ D H η).Checks g m σ := by
  let M := R.table m σ D H η
  have hp (i l v) (h : M.weight i l v ≠ 0) : R.pass m σ D H η i l v := (M.supported h).1
  exact ⟨hx,hy,fun i l v h => (hp i l v h).2.1.1.1,fun i l v h => (hp i l v h).2.2.1.1.1,
    fun i l v h => (hp i l v h).2.2.2⟩

end Rules
end Passage
end AH.Census.Group.Heat.Motion
