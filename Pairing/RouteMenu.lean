module

public import Pairing.BinJoint
public import Pairing.TrafPositive
public import Pairing.ReadManifest

/-! # Separate the intrinsic support of one timed row from the traffic -/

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

variable {Ω : Type} {g : Spectral.Grid δ L} {T T' : Record X (side n)}
    {R : Rules g A A' ι Y J J' Ω} {a : Dial n X J} {F : Traffic B X} {w₀ : Word B I}

def ownBand (A : B → Bin n) (δ : I → X) (u : B → ℝ) (a : Dial n X J)
    (m : ℕ) (σ D H η : ℝ) (x : X) (w : Word B I) :=
  solo (regime I m σ) (first A) u ((runway I m σ)^2) ((m:ℝ)^2 * runway I m σ) σ H D w ∧
    Accurate a A δ u η x w ∧ ∀ b ∈ edgeTimes (first A), w b = none

omit [Fintype X] in
theorem ownBand.of_allowed (h : accepts A δ u F a m σ D H η x w₀) (he : BoundaryTimes F A) :
    ownBand A δ u a m σ D H η x w₀ := by
  refine ⟨h.1,h.2.2,fun b hb => ?_⟩
  by_contra hn
  exact h.2.1.2 b hn (first A b) (by simp) (he b hb _)

structure RouteMenu (A : B → Bin n) (A' : C → Bin n) (X J J' : Type) where
  mid : Bool → X
  u : B → ℝ
  u' : C → ℝ
  early : X → Dial n X J
  late : X → Dial n X J'
  permit : X → X → Option Bool → Prop

namespace RouteMenu
variable (M : RouteMenu A A' X J J')

def issued (g : Spectral.Grid δ L) (m : ℕ) (σ D H η : ℝ)
    (x y : X) (s : Option Bool) (v : Route X I A A') : Prop :=
  M.permit x y s ∧
    ownBand A δ M.u (M.early x) m σ D H η x v.1.2.2.1 ∧
    ownBand A' δ M.u' (M.late y) m σ D H η v.1.2.1 v.1.2.2.2 ∧
    (s = none → ∀ b, gapRadius I m σ < mileage g (v.1.1 - M.mid b)) ∧
    timed (M.early x) (M.late y) A A' δ x v ≠ 0

end RouteMenu

end Passage
end AH.Census.Group.Heat.Motion
