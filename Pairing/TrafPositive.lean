module

public import Pairing.TrafRules
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positivity of the full fare on a permitted route with supported jump times -/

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
  (R : Rules g A A' ι Y J J' Ω)
local notation "𝘧" => (R.table m σ D H η)
local notation "𝘬" => (R.pass m σ D H η i l v)
local notation "𝘵" => (timed (R.a i l) (R.a' i l) A A' δ (R.x i) v)
local notation "𝘷" => (valid δ (fun _ _ _ => True) (fun _ _ _ => True) (R.x i) (R.y l.y) R.mid l.s (Sigma.fst v))
local notation "𝘸" => (Table.weight 𝘧 i l v)

omit [Fintype X]

theorem accurate_law {a : Dial n X J} {w₀ : Word B I} (hη : 0 < η)
    (h : Accurate a A δ u η x w₀) : law (fun _ => 1) u w₀ ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun b _ => ?_
  unfold chance
  apply mul_ne_zero (Real.exp_ne_zero _)
  cases he : w₀ b with
  | none => exact one_ne_zero
  | some j =>
    have hv : 0 < u b := pos_of_mul_pos_right
      ((abs_nonneg _).trans_lt (h ⟨b,by simp [he]⟩)) (by positivity)
    exact mul_ne_zero hv.ne' one_ne_zero

theorem Rules.admits (hη : 0 < η) (hk : 𝘬) (hv : 𝘷) (ht : 𝘵 ≠ 0) :
    𝘸 ≠ 0 := by
  refine mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero (mul_ne_zero ?_ ht) ?_)
  · change pay δ R.u R.u' (fun _ _ _ => True) (fun _ _ _ => True)
      (R.x i) (R.y l.y) R.mid l.s v.1 ≠ 0
    unfold pay part
    rw [ite_eq_left hv.1,ite_eq_left hv.2.1,ite_eq_left hv.2.2]
    exact mul_ne_zero (accurate_law hη hk.2.1.2.2) (accurate_law hη hk.2.2.1.2.2)
  change rebate A A' δ R.u R.u' _ _ (R.x i) (R.pass m σ D H η i l) v ≠ 0
  rw [rebate,ite_eq_left hk]
  exact Real.exp_ne_zero _

end Passage
end AH.Census.Group.Heat.Motion
