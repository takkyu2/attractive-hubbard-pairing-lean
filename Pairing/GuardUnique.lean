module

public import Pairing.GuardRecord
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reversibility of a full recording and retention of each inserted move -/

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
local notation "ℓ" => line r w

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}
local notation "ℓ₁" => line r' w'
local notation "𝓓" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ S
local notation "𝓓₁" => Roll.Background.inside M.tolls.graph M.weight ℓ₁ f₁ S

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S
local notation "𝐆" => g.frame 𝐄 φ ℓ₁ f₁ S

theorem ChecksOn.pins (h : 𝐏) : Injective C₀.loss := by
  apply loss_injective h.geom.shows
  intro a b he
  by_contra hn
  have ha : (!b) = a := by cases a <;> cases b <;> first | rfl | exact False.elim (hn rfl)
  exact h.apart b (.inl ((congrArg M.mid ha).trans he))

set_option maxHeartbeats 950000 in
theorem undo (h : 𝐏) (hw : singly w) (hw' : singly w') (hf : 𝓓) (hf' : 𝓓₁)
    (he : 𝐅 = 𝐆) (hS : S = univ) : r = r' ∧ w = w' ∧ f₀ = f₁ :=
  g.inject h.near hw hw' hf hf' h.simple h.geom.disjoint h.geom.y
    h.geom.spaces.planes.toDistinct h.pins (h.fix.cover h.geom.shows).2.2.2
    (g.admissible h hw hf) (g.admissible h hw' hf') (g.inserted h hw hf) (g.inserted h hw' hf')
    (fun _ hq => witnessed (g.packed h hf) hq) (fun _ hq => witnessed (g.packed h hf') hq)
    (fun _ hq => (g.inserts h hw hf).regions h.fix hq)
    (fun _ hq => (g.inserts h hw' hf').regions h.fix hq) he hS

theorem contains_all (h : 𝐏) (hf : 𝓓) (hi : i ∈ S) :
    Pulse.trim stock₀ (𝔽 i) = 𝔽 i := by
  refine trim_whole fun q hq => ?_
  exact ⟨_,g.packed h hf i hi _ hq _ q.leg_lower,q.leg_lower⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
