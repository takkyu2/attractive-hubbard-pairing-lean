module

public import Pairing.CutMiddle
public import Pairing.CutShape
import Mathlib.Tactic.Ring

/-! # At the cut faces the sum of row gradients depends only on the two endpoint sets -/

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
local notation "𝓓" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ S

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {s₀ : Strip X I (side n)}
local notation "𝔈" => (s₀.lo < τ₀ ∨ τ₂ ≤ s₀.hi)
local notation "𝔽₀" => (overlay φ (rider 𝐄 ℓ 𝔽) S)

theorem edge_net (h : 𝐏) (hw : singly w) (hf : 𝓓)
    (hs : uncolored I T s₀) (he : 𝔈) (hu : S = univ) :
    gradient 𝔽₀ s₀ = gradient φ s₀ +
      (∑ i, Pulse.unit s₀ (C₀.early i)) - ∑ y, Pulse.unit s₀ (C₀.late y) := by
  have ha := g.admissible h hw hf
  have hh (i : ι) (hi : i ∈ S) :
      gradient (rider 𝐄 ℓ 𝔽 i) s₀ =
        Pulse.unit s₀ (C₀.early i) - Pulse.unit s₀ (C₀.late (r i)) := by
    rw [ha.ends.effect hs (ha.windows i hi),pathNet,middle_off h he]
    have hz (q) (hq : q ∈ 𝔽 i) : Pulse.incidence s₀ q = 0 := by
      refine Pulse.untouched (fun hleg => ?_)
      obtain ⟨hl,hr⟩ := (g.taken hf hi).limits h.geom.early h.geom.late hq hleg
      exact he.elim hl.not_gt hr.not_ge
    rw [sum_eq_zero hz,pending]
    simp only [Fibre.line]
    ring
  rw [Pulse.net,sum_congr rfl hh,hu,sum_sub_distrib,
    Equiv.sum_comp r (fun y => Pulse.unit s₀ (C₀.late y))]
  ring

theorem edge_field {z₀ : Bool} (h : 𝐏) (hw : singly w) (hf : 𝓓)
    {u : Stamp (side n) (Sweep.width X I)}
    (hp : atPin (finePins I T) u x z₀)
    (he : u < τ₀ ∨ τ₂ ≤ u) : 𝔽₀ (u,x) = φ (u,x) := by
  obtain ⟨v,rfl,_⟩ := (fine_some I T).mp hp
  rw [overlay,add_eq_left]
  refine sum_eq_zero fun j hj => ((g.inserts h hw hf).bits _ hj).outside v x ?_ ?_
  · intro hh
    obtain ⟨hl,hr⟩ := (h.geom.early.exacts _).mp hh
    exact he.elim hl.not_gt (hr.trans_le h.geom.late.ordered).not_ge
  intro hh
  obtain ⟨hl,hr⟩ := (h.geom.late.exacts _).mp hh
  exact he.elim (h.geom.early.ordered.trans hl).not_gt hr.not_ge

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
