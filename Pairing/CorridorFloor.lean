module

public import Pairing.CorridorPay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Microscopic lower bounds in both sectors of the interacting path table -/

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
local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "a₇" => ((w₇)^2)
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "k₈" => gapRadius I m σ
local notation "d₁" => first A
local notation "d₂" => first A'

namespace Rules
variable (R : Rules g A A' ι Y J J' Ω)
local notation "M₀" => (R.table m σ D H η)
local notation "x₀" => R.x i
local notation "y₀" => R.y l.y
local notation "W₀" => Table.weight M₀ i l
local notation "b₀" => (R.board)
local notation "v₈" => loadScale I m σ
local notation "a₈" => tubeMass I D
local notation "σ₀" => σ^Fintype.card I

variable {t : Trip X B C I} {A₁ : X → X → Word B I → Prop} {A₂ : X → X → Word C I → Prop}

variable {α α' : Type} [Fintype α] [Fintype α']
    {z₀ : α → X} {w₀ : α → Word B I} {z₁ : α' → X} {w₁ : α' → Word C I}
    {U : Finset X}
local notation "P₆" => admit z₀ w₀ δ Γ₇ d₁ R.u a₇ R₇ σ H D
local notation "P₇" => admit z₁ w₁ δ Γ₇ d₂ R.u' a₇ R₇ σ H D
local notation "f₆" => arrival z₀ w₀ δ

variable (hη : 0 < η) (he : 12*η ≤ 1) (hp : R.board.permit i l)
    (hD : 0 ≤ D*σ) (h₁ : 0 < ∑ b, R.u b) (h₂ : 0 < ∑ b, R.u' b)
    (hc : Corridor g A R.u R.early (R.a i l) m σ D H η (R.x i) z₀ w₀)
    (hc' : Corridor g A' R.u' R.late (R.a' i l) m σ D H η (R.y l.y) z₁ w₁)
include hD h₁ h₂ hc hc'

variable [NeZero L] [Nonempty I] (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L (first A) R.u σ H η)
    (s₂ : IntervalCheck L (first A') R.u' σ H η)
    {b b' c₀ c' z : X}
    (t₁ : Samples g z₀ w₀ (first A) R.u m N σ Z b c₀)
    (t₂ : Samples g z₁ w₁ (first A') R.u' m N σ Z b' c')
    (hz : D*σ ≤ Z+1) (hx : inBox g Z (b-R.x i)) (hy : inBox g Z (c'-R.y l.y))
    (hi : away g z₀ (gapRadius I m σ) (R.x i))
    (hj : away g (arrival z₁ w₁ δ) (gapRadius I m σ) (R.y l.y))
local notation "l₈" => ⌊σ⌋₊
local notation "ℰ" => Real.exp (R.ν*((∑ b, R.u b) + (∑ b, R.u' b)))
include h s₁ s₂ t₁ t₂ hz hx hy hi hj hη he hp

theorem floor_cut {a : Bool} (hn : l.s = some a)
    (hl : inBox g Z (c₀-R.mid a)) (hr : inBox g Z (b'-R.mid (!a)))
    (hxe : inBox g (D*σ) (R.mid a-x₀)) (hfy : inBox g (D*σ) (y₀-R.mid (!a)))
    (hi' : away g f₆ k₈ (R.mid a)) (hj' : away g z₁ k₈ (R.mid (!a))) :
    2*(M₀).grant D/units (σ₀) l.s ≤ ∑ v, W₀ v := by
  have hh := floor_open g h s₁ s₂ z₀ w₀ z₁ w₁ t₁ t₂ hz hx hy hi hj
    (p := R.mid) (i := a) hl hr hxe hfy hi' hj'
    (R.open_payment hη he hp hD h₁ h₂ hc hc' hn)
  rw [(M₀).weight_sum,units,ite_eq_right (by simp [hn])]
  change 2*(ℰ*(a₈)^2/4)/(σ₀)^2 ≤ ℰ * _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  conv_rhs => rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [show 0 ≤ ℰ*(a₈)^2 by positivity])
    (sq_nonneg _)

theorem floor_plain (s₀ : Roomy I k m σ D H ε c)
    (hn : l.s = none) (hs : 2*l₈ < L)
    (hc₀ : inBox g (Z-l₈) (c₀-z)) (hb₀ : inBox g (Z-l₈) (b'-z))
    (hxz : inBox g (D*σ-l₈) (z-x₀)) (hzy : inBox g (D*σ-l₈) (y₀-z))
    (hw : (U.card:ℝ) ≤ c*v₈) (ha : ∀ j, f₆ j ∈ U) (hb : ∀ j, z₁ j ∈ U)
    (hm : ∀ b, R.mid b ∈ U) :
    2*(M₀).grant D/units (σ₀) l.s ≤ ∑ v, W₀ v := by
  have hh := floor_closed g h s₁ s₂ s₀ z₀ w₀ z₁ w₁ t₁ t₂ hz hx hy hi hj hs hc₀ hb₀
    hxz hzy hw ha hb (P := fun x r w => P₆ x r w ∧ r ∉ taboo g k₈ U) (P' := P₇)
    (fun _ hw _ hr => ⟨hr,hw⟩) (fun _ _ _ hr => hr)
    (R.closed_payment hη he hp hD h₁ h₂ hc hc' hn hm)
  rw [(M₀).weight_sum,units,ite_eq_left hn]
  change 2*(ℰ*(a₈)^2/4)/σ₀ ≤ ℰ * _
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)

end Rules
end Passage
end AH.Census.Group.Heat.Motion
