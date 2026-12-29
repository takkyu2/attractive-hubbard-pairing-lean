module

public import Pairing.CorridorClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two measured clock corridors pay for the entire comparison bridge -/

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
local notation "D₀" => Table.base M₀ i l

variable {t : Trip X B C I} {A₁ : X → X → Word B I → Prop} {A₂ : X → X → Word C I → Prop}

variable {α α' : Type} [Fintype α] [Fintype α']
    {z₀ : α → X} {w₀ : α → Word B I} {z₁ : α' → X} {w₁ : α' → Word C I}
    {U : Finset X}
local notation "P₆" => admit z₀ w₀ δ Γ₇ d₁ R.u a₇ R₇ σ H D
local notation "P₇" => admit z₁ w₁ δ Γ₇ d₂ R.u' a₇ R₇ σ H D
local notation "L₀" => valid δ P₆ P₇ x₀ y₀ R.mid

variable (hη : 0 < η) (he : 12*η ≤ 1) (hp : R.board.permit i l)
    (hD : 0 ≤ D*σ) (h₁ : 0 < ∑ b, R.u b) (h₂ : 0 < ∑ b, R.u' b)
    (hc : Corridor g A R.u R.early (R.a i l) m σ D H η (R.x i) z₀ w₀)
    (hc' : Corridor g A' R.u' R.late (R.a' i l) m σ D H η (R.y l.y) z₁ w₁)
include hD h₁ h₂ hc hc'

omit [Fintype X]
theorem cover (ht : L₀ l.s t)
    (hb : l.s = none → ∀ b, k₈ < mileage g (t.1 - R.mid b)) :
    R.passes i l m σ D H η t :=
  ⟨hc.funds g R.time h₁ (still g hD _) ht.2.1.1,
    hc'.to_end g R.time' h₂ ht.2.2.1 ht.2.2.2,hb⟩

include hη he hp

theorem open_payment {b : Bool} (hb : l.s = some b) (t : Trip X B C I) :
    pay δ R.u R.u' P₆ P₇ x₀ y₀ R.mid (some b) t ≤ subtotal D₀ t := by
  rw [← hb]
  apply R.earn hη he hp
  intro hh
  exact R.cover hD h₁ h₂ hc hc' hh (by simp [hb])

theorem closed_payment [NeZero L] (hn : l.s = none) (hm : ∀ b, R.mid b ∈ U)
    (t : Trip X B C I) :
    pay δ R.u R.u' (fun x z w => P₆ x z w ∧ z ∉ taboo g k₈ U)
      P₇ x₀ y₀ R.mid none t ≤ subtotal D₀ t := by
  rw [← hn]
  apply R.earn hη he hp
  rintro ⟨h,⟨⟨h₀,hz⟩,ht⟩,ht'⟩
  refine R.cover hD h₁ h₂ hc hc' ⟨h,⟨h₀,ht⟩,ht'⟩ (fun _ b => ?_)
  have hh := outside_taboo g hz (hm b)
  rw [miles_comm] at hh
  exact_mod_cast hh

end Rules
end Passage
end AH.Census.Group.Heat.Motion
