module

public import Pairing.FareCap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint separation and the regularity of a single prescribed competitor -/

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
local notation "R₀" => Route X I A A'

variable [NeZero L] (g : Spectral.Grid δ L)
    (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L (first A) M.u σ H η)
    (s₂ : IntervalCheck L (first A') M.u' σ H η)
local notation "w₇" => runway I m σ
local notation "a₇" => ((w₇)^2)
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "k₈" => gapRadius I m σ
local notation "d₁" => first A
local notation "d₂" => first A'

local notation "t₃" => (Sigma.fst v')
local notation "b₁" => (one (M.x j))
local notation "b₂" => (one (t₃.2.1))
local notation "r₁" => (path (t₃.2.2.1))
local notation "r₂" => (path (t₃.2.2.2))
local notation "e₁" => (arrival b₁ r₁ δ)
local notation "e₂" => (arrival b₂ r₂ δ)
local notation "F₃" => (fun a : Route X I A A' => ¬free δ d₁ d₂ M.u M.u' (M.x i) (M.x j) (Sigma.fst a) t₃)

structure Checks (M : Table δ A A' ι Y J J') (g : Spectral.Grid δ L) (m : ℕ) (σ : ℝ) : Prop where
  xgap : ∀ i j, i ≠ j → gapRadius I m σ < mileage g (M.x j - M.x i)
  ygap : ∀ a b, a ≠ b → gapRadius I m σ < mileage g (M.y b - M.y a)
  left : ∀ i l v, M.weight i l v ≠ 0 →
    preparedBoth (regime I m σ) (first A) M.u ((runway I m σ)^2)
      ((m:ℝ)^2 * runway I m σ) v.1.2.2.1
  right : ∀ i l v, M.weight i l v ≠ 0 →
    preparedBoth (regime I m σ) (first A') M.u' ((runway I m σ)^2)
      ((m:ℝ)^2 * runway I m σ) v.1.2.2.2
  mid : ∀ i l v, M.weight i l v ≠ 0 → l.s = none → ∀ b,
    gapRadius I m σ < mileage g (v.1.1 - M.mid b)

omit [Fintype X] [NeZero L]

theorem earlier_end (hv : M.weight j l' v' ≠ 0) (t : Unit) : e₁ t = t₃.1 := by
  simp only [arrival,one,path,(M.supported hv).2.2.1,add_sub_cancel]

theorem later_end (hv : M.weight j l' v' ≠ 0) (t : Unit) : e₂ t = M.y l'.y := by
  simp only [arrival,one,path,(M.supported hv).2.2.2,add_sub_cancel]

omit [Fintype I] [Nonempty J] [Nonempty J'] in
theorem loses (a : R₀) (ha : F₃ a) (y : X) :
    ¬ok (respect b₁ r₁ δ d₁) (respect b₂ r₂ δ d₂) (M.x i) y a.1 :=
  fun hh => ha (ok_free (s' := t₃) hh)

variable {g M}
theorem Checks.sides (hr : M.Checks g m σ) (hne : i ≠ j)
    (ha : Tolls.compatible l l') (hv : M.weight j l' v' ≠ 0) :
    away g b₁ k₈ (M.x i) ∧ away g e₂ k₈ (M.y l.y) := by
  constructor
  · intro t
    exact_mod_cast hr.xgap i j hne
  intro t
  rw [M.later_end hv]
  exact_mod_cast hr.ygap _ _ ha.1

theorem Checks.gap (hr : M.Checks g m σ) (ho : l'.s = none)
    (hv : M.weight j l' v' ≠ 0) (b : Bool) :
    away g e₁ k₈ (M.mid b) ∧ away g b₂ k₈ (M.mid (!b)) := by
  have hh := (M.supported hv).2.1
  rw [ho] at hh
  change t₃.1 = t₃.2.1 at hh
  constructor
  · intro t
    rw [M.earlier_end hv]
    exact_mod_cast hr.mid j l' v' hv ho b
  intro t
  simp only [one,← hh]
  exact_mod_cast hr.mid j l' v' hv ho (!b)

end Table
end Passage
end AH.Census.Group.Heat.Motion
