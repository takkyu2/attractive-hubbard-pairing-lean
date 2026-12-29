module

public import Pairing.FareChange
public import Pairing.TripFloor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ceiling and normalization for contact tests on the interacting table -/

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

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "Θ" => ((∑ b, M.u b) + (∑ b, M.u' b))
local notation "ℰ" => Real.exp (M.ν*Θ)
local notation "R₀" => Route X I A A'
local notation "W₀" => M.weight i l
local notation "D₀" => M.base i l

variable [NeZero L] (g : Spectral.Grid δ L)
    (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L (first A) M.u σ H η)
    (s₂ : IntervalCheck L (first A') M.u' σ H η)
local notation "b₈" => (8:ℝ)^Fintype.card I
local notation "σ₀" => σ^Fintype.card I
local notation "w₇" => runway I m σ
local notation "a₇" => ((w₇)^2)
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "p₀" => pay δ M.u M.u' (fun _ _ _ => True) (fun _ _ _ => True) (M.x i) (M.y l.y) M.mid

omit [Fintype X] in
theorem base_nn (v : R₀) : 0 ≤ D₀ v :=
  (priced M.phys.left M.phys.right M.phys.bounded).nonneg _

omit [Fintype X] in
theorem upper (t : Trip X B C I) : subtotal D₀ t ≤ p₀ l.s t :=
  (priced M.phys.left M.phys.right M.phys.bounded).ceiling _

theorem event (F : R₀ → Prop) [DecidablePred F] :
    (∑ v, if F v then W₀ v else 0) = ℰ * ∑ v, if F v then D₀ v else 0 := by
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases hh : F v
  · rw [ite_eq_left hh,ite_eq_left hh]; rfl
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero]

include g h s₁ s₂

theorem cap (i : ι) (y : Y) :
    (∑ v, M.weight i ⟨y,none⟩ v) ≤ ℰ*b₈/σ₀ := by
  rw [M.weight_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (ceiling_closed g h s₁ s₂ (M.upper (i := i) (l := ⟨y,none⟩))) (Real.exp_pos _).le

theorem cap_open (i : ι) (y : Y) (j : Bool) :
    (∑ v, M.weight i ⟨y,some j⟩ v) ≤ ℰ*(b₈)^2/(σ₀)^2 := by
  rw [M.weight_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (ceiling_open g h s₁ s₂ (M.upper (i := i) (l := ⟨y,some j⟩))) (Real.exp_pos _).le

end Table
end Passage
end AH.Census.Group.Heat.Motion
