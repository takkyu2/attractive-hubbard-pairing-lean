module

public import Pairing.RouteMenu

/-! # Calibrating a menu against different site enumerations -/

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
variable {K K' : Type} [Nonempty K] [Nonempty K'] {M : RouteMenu A A' X K K'}

def soloWord (I : Type) [Fintype I] (A : B → Bin n) (u : B → ℝ)
    (m : ℕ) (σ D H : ℝ) (w : Word B I) :=
  solo (regime I m σ) (first A) u ((runway I m σ)^2) ((m:ℝ)^2 * runway I m σ) σ H D w

structure SameDial (A : B → Bin n) (δ : I → X) (u : B → ℝ) (η : ℝ)
    (a : Dial n X K) (a' : Dial n X J) (x : X) (w : Word B I) : Prop where
  accurate : Accurate a A δ u η x w ↔ Accurate a' A δ u η x w
  time : ∀ z, timing a A δ x w z = timing a' A δ x w z

namespace RouteMenu

structure Matches (M : RouteMenu A A' X K K') (R : Rules g A A' ι Y J J' Ω)
    (m : ℕ) (σ D H η : ℝ) : Prop where
  mid : M.mid = R.mid
  firstTime : M.u = R.u
  lastTime : M.u' = R.u'
  early : ∀ i l w, soloWord I A R.u m σ D H w →
    SameDial A δ R.u η (M.early (R.x i)) (R.a i l) (R.x i) w
  late : ∀ i l x w, dest δ w = R.y l.y - x → soloWord I A' R.u' m σ D H w →
    SameDial A' δ R.u' η (M.late (R.y l.y)) (R.a' i l) x w
  permit : ∀ i l, M.permit (R.x i) (R.y l.y) l.s ↔ R.board.permit i l

end RouteMenu

end Passage
end AH.Census.Group.Heat.Motion
