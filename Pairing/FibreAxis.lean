module

public import Pairing.FibreLive
public import Pairing.AxisScore

/-! # Lifts and scores specified solely on the original interacting trajectories -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

namespace Mix
variable [Fintype J] (M : Mix u v p η J)

open Quotas

structure Axis (M : Mix u v p η J) (N : ℕ) (s : E → ℤ) where
  start : ∀ j, (M.part j).I → ℤ
  finish : ∀ j, (M.part j).Y → ℤ
  base : C → ℤ
  chart : ∀ j, Assigned.Chart u v (M.part j).d N (finish j) base s
  rise : ∀ j, (M.part j).Perm → ((M.part j).I → (M.part j).X) → (M.part j).I → ℤ
  small : ∀ j r f, M.live j r f → ∀ i, Assigned.From N (start j i)
    (finish j (r i)) (rise j r f i)

namespace Axis
variable {M} {N : ℕ} {s : E → ℤ} (A : M.Axis N s)

def axis : M.plan.Axis N s where
  start x := A.start x.1
  finish x := A.finish x.1
  base := A.base
  chart x := A.chart x.1

def step (o : M.plan.Out) : M.plan.I o.1 → ℤ :=
  A.rise o.1.1 o.2.1 (M.used o)

def displacement : M.Field := fun j r f => ((∑ i, A.rise j r f i : ℤ):ℝ) / N

def error (W : M.Field) (B : ℝ) :=
  ∀ j r f r' f', M.live j r f → M.live j r' f' →
    |W j r f - W j r' f' - (A.displacement j r f - A.displacement j r' f')| ≤ B

omit [Fintype J] in
theorem short {o : M.plan.Out} (h : M.supported o) :
    A.axis.short o (A.step o) := A.small _ _ _ h

omit [Fintype J] in
theorem diff {W : M.Field} {B : ℝ} (he : A.error W B) {o w : M.plan.Out}
    (ho : M.supported o) (hw : M.supported w) (hk : M.plan.index o = M.plan.index w) :
    |M.read W o - M.read W w -
      (((∑ i, A.step o i : ℤ):ℝ)/N - ((∑ i, A.step w i : ℤ):ℝ)/N)| ≤ B := by
  rcases o with ⟨⟨j,t⟩,r,a,b⟩
  rcases w with ⟨⟨j',t'⟩,r',a',b'⟩
  have hh : j = j' := congrArg (fun k : M.plan.Key => k.1.1) hk
  subst j'
  exact he _ _ _ _ _ ho hw

end Axis
end Mix
end AH.Fibre
