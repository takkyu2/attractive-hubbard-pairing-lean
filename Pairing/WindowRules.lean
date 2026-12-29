module

public import Pairing.CorridorNear
public import Pairing.WindowBill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform bounds for the instantaneous cuts and all tube-restricted routes -/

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

namespace Rules
variable (R : Rules g A A' ι Y J J' Ω)
local notation "M₀" => (R.table m σ D H η)
local notation "W₀" => Table.weight M₀ i l

variable {π : X → Ω} {r₀ : ℕ}
local notation "d₀" => R.dist
local notation "o₀" => R.board.origin

variable {R} (hm : R.Map π σ D H r₀)
    (hl : 0 < ∑ b, R.u b) (hr : 0 < ∑ b, R.u' b)
local notation "w₇₀" => (Prod.snd (Prod.snd (Prod.snd (Sigma.fst v))))
local notation "x₇" => (Prod.fst (Prod.snd (Sigma.fst v)))
include hm
omit [Fintype X]

theorem Map.endpoint (hv : W₀ v ≠ 0) :
    d₀ (o₀ i) (π (R.y l.y)) ≤ 2*r₀ := by
  have hd := ((M₀).supported hv).2.2.2
  have hz := solo.last g (R.paid hv).2.2.1.1
  change dest δ w₇₀ = R.y l.y - x₇ at hd
  rw [hd] at hz
  rw [two_mul]
  exact (R.metric.tri _ (π x₇) _).trans
    (Nat.add_le_add (hm.midpoint hv) (hm.last _ _ hz))

theorem Map.central (hv : W₀ v ≠ 0) (b : Bool) (hs : l.s = some b) :
    d₀ (o₀ i) (π (R.mid b)) ≤ 2*r₀ ∧ d₀ (o₀ i) (π (R.mid (!b))) ≤ 2*r₀ := by
  have hh : middle R.mid v.1.1 x₇ l.s := ((M₀).supported hv).2.1
  rw [hs] at hh
  have ht := (hm.midpoint hv).trans (show r₀ ≤ 2*r₀ by omega)
  rw [show x₇ = R.mid (!b) from hh.2] at ht
  refine ⟨(R.metric.tri _ (π (R.mid (!b))) _).trans (Nat.add_le_add ht ?_ |>.trans (Nat.add_zero _).le),ht⟩
  rw [R.metric.symm,hm.pin,hm.pin,hm.pinch]

theorem Map.bounded (hl : 0 < ∑ b, R.u b) (hr : 0 < ∑ b, R.u' b)
    (hl' : (∑ b, R.u b) ≤ 4*σ^2) (hr' : (∑ b, R.u' b) ≤ 4*σ^2) :
    Table.Recorder.BoundedRoutes M₀ π R.dist (2*r₀) (2*moves I m σ) := by
  refine ⟨R.metric,hm.step,?_,?_,?_,?_,fun _ _ _ hv => (R.grade hl' hr' hv).2.2⟩
  · intro i l v hv k
    exact (hm.x i).symm ▸ hm.front hl hv k
  · intro i l v hv k
    exact (hm.x i).symm ▸ hm.rear hr hv k
  · intro i l v hv
    exact (hm.x i).symm ▸ hm.endpoint hv
  intro i l v hv z hz
  exact (hm.x i).symm ▸ hm.central hv z hz

end Rules
end Passage
end AH.Census.Group.Heat.Motion
