module

public import Pairing.ExteriorGate
public import Pairing.GateDiagonal
public import Pairing.AverageRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # From the points in the fine sweep to a rectangle integral of the probes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Wick.Clock GibbsTrace Records
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {N : ℕ} {R : Record X N}
  {v w : Fin N} {s : Stamp N (width X I)}

local notation "m" => width X I
local notation "τ" => tick m

local notation "B" => runBand X I
local notation "J" => unionBand (X := X) (I := I)
local notation "M" => spacetime δ t U μ β i R
local notation "Λ" => lines δ t U μ β R
local notation "ℛ" => finePins I R
local notation "d" => (m+1 : ℕ)
local notation "b" => (dt N * (β*t))

variable {q : ℝ}
local notation "D" => (envelope X I β t / q)

variable {S W : Finset (Fin N)} {P Q : Finset (Index X I)}
  {f g : Index X I → X} {p r : Point X I N → ℝ} {a : ℝ}
local notation "C" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))
local notation "D₀" => (β*t/a)^2

def rect (δ : I → X) (t U μ β : ℝ) (i : I) (R : Record X N)
    (a : ℝ) (S W : Finset (Fin N)) (x y : X) :=
  (dt N * a)^2 * ∑ v ∈ S, ∑ w ∈ W, |distinctRead δ t U μ β i R v w x y|

theorem single_rectangle (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hq : 0 < q) (hr : q ≤ |(M).det|) (hb : 4*(d:ℝ)*b ≤ 1) (ha : 0 < a)
    (hN : 0 < N) (j k : Index X I) (x y : X) :
    b^2 * ∑ v ∈ inUse R S, ∑ w ∈ inUse R W, |M⁻¹ (gateSlot w k,x) (gateSlot v j,y)| ≤
      D₀ * rect δ t U μ β i R a W S x y + dt N * C := by
  rw [sum_comm]
  have hd : 0 ≤ readingDrift X I β t q := by unfold readingDrift envelope; positivity
  have hc : 0 ≤ coincide X I β t q := by unfold coincide envelope; positivity
  refine (average_bound (S := inUse R W) (W := inUse R S) hN hd hc
    (fun w v => |M⁻¹ (gateSlot w k,x) (gateSlot v j,y)|)
    (fun w v => |distinctRead δ t U μ β i R w v x y|)
    (fun w h₁ v h₂ => all_stages ht hβ hμ hq hr hb (mem_filter.mp h₁).2
      (mem_filter.mp h₂).2 k j x y) (β*t)).trans ?_
  refine add_le_add ?_ le_rfl
  rw [rect,← mul_assoc D₀,← mul_pow,show β*t/a*(dt N*a) = b by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)).trans ?_
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => abs_nonneg _)

open Wick.Patch

theorem double_rectangle (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hq : 0 < q) (hr : q ≤ |(M).det|) (hb : 4*(d:ℝ)*b ≤ 1) (ha : 0 < a)
    (hN : 0 < N) (hp : Contact R p S P f b)
    (hu : Contact R r W Q g b) {V : ℝ}
    (hv : ∀ j ∈ P, ∀ k ∈ Q, rect δ t U μ β i R a W S (g k) (f j) ≤ V) :
    tension p r (M⁻¹.map abs) ≤ P.card * (Q.card * (D₀ * V + dt N * C)) := by
  apply (hp.pair hu M⁻¹).trans
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j hj => ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun k hk =>
    (single_rectangle (S := S) ht hβ hμ hq hr hb ha hN j k (g k) (f j)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hv j hj k hk) (sq_nonneg _)) le_rfl)

end AH.Sweep
