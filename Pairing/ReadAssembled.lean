module

public import Pairing.ReadTrace

/-! # The physical descent from a moving site is unique even across different exteriors -/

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
local notation "𝔸" => joinMoves base₀ 𝔽 S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖠" => Socket.links C₀ ℓ S

local notation "𝗑" => Pulse.trim stock₀ 𝔸

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐓" => Socket.links 𝐄 ℓ S
local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S
local notation "𝐇" => Included 𝐓 stock₀
local notation "𝐐" => (fun i : 𝐇 => Ends.col 𝖠 (Subtype.val i))
local notation "𝐑" => (fun i : 𝐇 => Ends.row 𝖠 (Subtype.val i))

variable {s₀ : Strip X I (side n)}

theorem tokens_inside (h : 𝐏) (hw : singly w) (hf : 𝓓)
    (q : Block X I n) (ho : openHop δ 𝐅 q) (hg : ∀ s, q.leg s → s ∈ stock₀)
    (hv : q.valid (finePins I 𝐅)) : q ∈ 𝔸 := by
  have ha := (g.inserted h hw hf).use
  have hh : guarded δ T 𝗑 𝐑 𝐐 := ha.reverse
  exact (trim_mem.mp ((ha.build.identify (hh.copy ha.clock) ho hg).mpr hv)).1

theorem active_row (h : 𝐏) (hw : singly w) (hf : 𝓓) (hi : i ∈ S)
    (q : Block X I n) (hq : q ∈ 𝔽 i) : openHop δ 𝐅 q := by
  obtain ⟨hc,he⟩ := ((g.inserts h hw hf).steps i hi).regions hq
  exact (hc.hop h.simple he (g.regular h hf _ hi _ hq)).copy paint_clock

theorem traceable (h : 𝐏) (hw : singly w) (hf : 𝓓) (hi : i ∈ S)
    (he : Surrounds δ stock₀ S₁ A (M.x i) (f₀ i).1.2.2.1)
    (hl : Surrounds δ stock₀ S₂ A' (f₀ i).1.2.1 (f₀ i).1.2.2.2) :
    Traceable A A' δ 𝐅 (M.x i) (M.y (r i)) M.mid (w i) (f₀ i) := by
  have ha := g.inserts h hw hf
  have hy := g.present_in_output h hw hf hi
  have ho := g.active_row h hw hf hi
  obtain ⟨V₁,V₂,h₁,h₂,hv⟩ := g.taken hf hi
  rw [hv] at hy ho
  refine ⟨g.read_row h hw hf hi,
    SignedSteps.copied (h₁.transport paint_clock) (fun q hq => hy q (mem_union_left _ hq))
      (fun q hq => ho q (mem_union_left _ hq)),
    SignedSteps.copied (h₂.transport paint_clock) (fun q hq => hy q (mem_union_right _ hq))
      (fun q hq => ho q (mem_union_right _ hq)),?_,?_⟩
  · exact fun _ hb => identify_moves paint_clock ha.paths.front hi hb (ha.passes i hi).1
      h.env.clear h.geom.front.fill.1 h.geom.disjoint h₁.spread h₂.inside hv h.fix.gaps he
      (g.tokens_inside h hw hf)
  rw [union_comm] at hv
  exact fun _ hb => identify_moves paint_clock ha.paths.rear hi hb (ha.passes i hi).2
    h.env.clear' h.geom.rear.fill.1 h.geom.disjoint.symm h₂.spread h₁.inside hv h.fix.gaps hl
    (g.tokens_inside h hw hf)

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
