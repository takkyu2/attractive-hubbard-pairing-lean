module

public import Pairing.FareLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging each conflict to its own sector with a common volume-independent tolerance -/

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

variable [NeZero L] (g : Spectral.Grid δ L)
    (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L (first A) M.u σ H η)
    (s₂ : IntervalCheck L (first A') M.u' σ H η)
local notation "b₈" => (8:ℝ)^Fintype.card I
local notation "σ₀" => σ^Fintype.card I
local notation "a₈" => tubeMass I D
local notation "d₁" => first A
local notation "d₂" => first A'

variable [Nonempty I] (s₀ : Roomy I k m σ D H ε c)
    (hr : M.Checks g m σ) (hk : 1 ≤ k)
    (hne : i ≠ j) (ha : Tolls.compatible l l') (hv : M.weight j l' v' ≠ 0)

def top := ℰ * b₈
def grant (D : ℝ) := ℰ * (tubeMass I D)^2/4

omit [Fintype X] [AddCommGroup X] [Nonempty J] [Nonempty J'] [Nonempty I] in
theorem grant_pos : 0 < M.grant D := by
  have := tube_pos I D
  unfold grant
  positivity

def cheapEnough (I : Type) [Fintype I] (ε D q : ℝ) :=
  ε*(((8:ℝ)^Fintype.card I)^2+2) ≤ q*(tubeMass I D)^2/4

variable {q : ℝ} (hc : 2 ≤ c*loadScale I m σ) (hs : 0 < σ)
    (he : 0 ≤ ε) (hq : cheapEnough I ε D q)

include g h s₁ s₂ s₀ hr hk hc hs he hq

theorem small : M.tolls.small (fun l => q*M.grant D/units (σ₀) l.s) := by
  intro i j hn _ l l' hm v' hv
  let F := fun a : Route X I A A' => ¬free δ d₁ d₂ M.u M.u' (M.x i) (M.x j) a.1 v'.1
  refine le_trans (le_of_eq (sum_congr rfl ?_)) ((M.event (i := i) (l := l) F).le.trans ?_)
  · intro a _
    by_cases hf : F a
    · rw [ite_eq_left (show ¬(M.tolls.clear i j a v' ∧ M.tolls.cost i j a v' = 0) from hf),ite_eq_left hf]; rfl
    rw [ite_eq_right (show ¬¬(M.tolls.clear i j a v' ∧ M.tolls.cost i j a v' = 0) from hf),ite_eq_right hf]
  change ℰ * _ ≤ q*M.grant D/units (σ₀) l.s
  have ha := hm.1
  unfold cheapEnough at hq
  have hh : ℰ * (q*(a₈)^2/4) = q * M.grant D := by unfold grant; ring
  rcases hl : l.s with _|b
  · rw [units,ite_eq_left rfl,← hh,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((M.loss_closed g h s₁ s₂ s₀ hr hk hn ha hv hl hc).trans
      (div_le_div_of_nonneg_right hq (by positivity))) (Real.exp_pos _).le
  rw [units,ite_eq_right (by simp),← hh,mul_div_assoc]
  have hb : 2*ε*b₈ ≤ ε*((b₈)^2+2) := by
    rw [show 2*ε*b₈ = ε*(2*b₈) by ring]
    apply mul_le_mul_of_nonneg_left _ he
    nlinarith only [sq_nonneg (b₈-1)]
  exact mul_le_mul_of_nonneg_left ((M.loss_open g h s₁ s₂ s₀ hr hk hn ha hv hl).trans
    (div_le_div_of_nonneg_right (hb.trans hq) (by positivity))) (Real.exp_pos _).le

theorem sparse [Fintype ι] [Fintype Y] (hn : 0 ≤ q) :
    Roll.Background.Sparse M.tolls.graph M.weight (fun l => q*M.grant D/units (σ₀) l.s) :=
  M.tolls.sparse (M.small g h s₁ s₂ s₀ hr hk hc hs he hq)
    (fun _ => div_nonneg (mul_nonneg hn M.grant_pos.le) (units_pos (by positivity) _).le)

end Table
end Passage
end AH.Census.Group.Heat.Motion
