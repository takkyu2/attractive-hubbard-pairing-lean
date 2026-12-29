module

public import Pairing.CorridorMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An instantaneous change of sheet has zero shortcut distance for every route -/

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
local notation "w₇" => runway I m σ
local notation "d₁" => first A
local notation "d₂" => first A'

namespace Rules
variable (R : Rules g A A' ι Y J J' Ω)
local notation "M₀" => (R.table m σ D H η)
local notation "x₀" => R.x i
local notation "W₀" => Table.weight M₀ i l

variable {π : X → Ω} {r₀ : ℕ}
local notation "d₀" => R.dist
local notation "o₀" => R.board.origin

variable {R} (hm : R.Map π σ D H r₀)
    (hl : 0 < ∑ b, R.u b) (hr : 0 < ∑ b, R.u' b)
local notation "w₆" => (Prod.fst (Prod.snd (Prod.snd (Sigma.fst v))))
local notation "w₇₀" => (Prod.snd (Prod.snd (Prod.snd (Sigma.fst v))))
local notation "x₇" => (Prod.fst (Prod.snd (Sigma.fst v)))
include hm
omit [Fintype X]

theorem Map.front (hl : 0 < ∑ b, R.u b) (hv : W₀ v ≠ 0) (k : ℕ) :
    d₀ (o₀ i) (π (site δ d₁ x₀ w₆ k)) ≤ 2*r₀ := by
  have hh := (R.paid hv).2.1.1
  have he := hm.exit _ _ (solo_box g hh R.time hl x₀ k)
  rw [hm.x] at he
  exact he.trans (by omega)

theorem Map.midpoint (hv : W₀ v ≠ 0) : d₀ (o₀ i) (π x₇) ≤ r₀ := by
  obtain ⟨_,hc,hd,_⟩ := (M₀).supported hv
  have hz := solo.last g (R.paid hv).2.1.1
  change dest δ w₆ = v.1.1-x₀ at hd
  rw [hd] at hz
  have hx := hm.last _ _ hz
  rw [hm.x] at hx
  refine (R.metric.tri _ (π v.1.1) _).trans ?_
  rw [hm.jump (s := l.s) hc,add_zero]
  exact hx

theorem Map.rear (hr : 0 < ∑ b, R.u' b) (hv : W₀ v ≠ 0) (k : ℕ) :
    d₀ (o₀ i) (π (site δ d₂ x₇ w₇₀ k)) ≤ 2*r₀ := by
  rw [two_mul]
  have hh := (R.paid hv).2.2.1.1
  exact (R.metric.tri _ (π x₇) _).trans
    (add_le_add (hm.midpoint hv) (hm.exit _ _ (solo_box g hh R.time' hr x₇ k)))

omit [Fintype I] [Fintype B] [Fintype C] [Nonempty J] [Nonempty J'] in
theorem Map.far (hf : R.reach < d₀ (o₀ i) (o₀ j))
    (hx : d₀ (o₀ i) (π x) ≤ 2*r₀) (hy : d₀ (o₀ j) (π y) ≤ 2*r₀) :
    x ≠ y ∧ ¬nextTo δ x y := by
  have hn : ¬d₀ (π x) (π y) ≤ 1 := by
    intro hh
    rw [R.metric.symm] at hy
    exact hf.not_ge ((R.metric.tri _ (π y) _).trans
      ((add_le_add ((R.metric.tri _ (π x) _).trans (add_le_add hx hh)) hy).trans hm.reach))
  exact ⟨fun he => hn (by rw [he,R.metric.self]; decide),fun he => hn (hm.step x y he)⟩

include hl hr in
theorem Map.short : (M₀).tolls.short := by
  intro i j hf a b _ v v' hv hv'
  refine apart_free ?_ ?_
  · exact fun k k' => hm.far (i := i) (j := j) hf (hm.front hl hv k) (hm.front hl hv' k')
  exact fun k k' => hm.far (i := i) (j := j) hf (hm.rear hr hv k) (hm.rear hr hv' k')

end Rules
end Passage
end AH.Census.Group.Heat.Motion
