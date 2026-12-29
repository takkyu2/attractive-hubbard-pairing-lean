module

public import Pairing.GuardData
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reassembling a partial family under the background and time-plane conditions -/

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

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

open Pulse
variable {T T' : Record X (side n)} {V V' : Finset (Block X I n)}
    {t U μ β : ℝ} {h : ℕ} {S S' : Finset (Coord n)}
    {j : J ↪ X} {j' : J' ↪ X}
    {g : Steps w → Block X I n} {z : Slots A w}
    {G : Type} {F : J → G} {c₀ : G}

variable {v : Route X I A A'}

variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}

variable {v₂ : Fin (side n)} {u₂ : Node X I (side n)}

variable {ports : Socket ι Ξ (Strip X I (side n))} {links : Socket ι Ξ (Node X I (side n))}
    {κ : Type} {up down : κ → Strip X I (side n)}
local notation "𝒯" => terminals I α γ p τ₀ τ₁ τ₂

variable {u₃ : Node X I (side n)}
local notation "𝖠" => Socket.links ports ℓ Z₀
local notation "𝖣" => Socket.links 𝒯 ℓ Z₀

variable {G₀ : Finset (Strip X I (side n))}
local notation "𝐔" => joinMoves base parts Z₀
local notation "𝐓" => Pulse.trim G₀ 𝐔
local notation "𝐑" => Pulse.trim G₀ base

local notation "𝐑₀" => rider 𝒯 ℓ parts

local notation "𝗩" => Included 𝖣 G₀
local notation "𝗣" => (fun i : 𝗩 => Ends.row 𝖠 (Subtype.val i))
local notation "𝗤" => (fun i : 𝗩 => Ends.col 𝖠 (Subtype.val i))
local notation "𝔑" => AllPorts 𝒯 (fun u => u ∈ covered G₀)

namespace Insertions
variable (ins : Insertions δ T₀ A A' S S' τ τ' α γ p ℓ track parts τ₀ τ₁ τ₂ Z₀)
    (r : Strips T₀ A A' S S' L τ₀ τ₁ τ₂ α γ p ports)
    (env : Surroundings δ T₀ A A' τ τ' F₀ base)
include ins r env

theorem bits_clear : Pulse.Clear I T₀ F₀ 𝐑₀ Z₀ :=
  Follows.family r.front r.rear env.first env.last env.bits ins.bits ins.passes ins.paths.common

theorem distinct : Pulse.separate base parts Z₀ :=
  ⟨fun i hi => ((ins.steps i hi).screened r.front r.rear env.clear env.clear' (ins.passes i hi)).1,
    fun _ hi _ hj hn => ins.paths.distinct hi hj hn⟩

theorem no_cross (hc : CrossFree δ T₀ 𝐑) : CrossFree δ T₀ 𝐓 :=
  isolated_join hc (fun i hi => (ins.steps i hi).alone r.front r.rear r.disjoint)
    (fun i hi j hj hn => (ins.steps i hi).across (ins.steps j hj) r.front r.rear r.disjoint
      (ins.paths.common i hi j hj hn))
    (fun i hi => ((ins.steps i hi).screened r.front r.rear env.clear env.clear' (ins.passes i hi)).2)

variable [Fintype ι]
theorem usable (ht : 𝔑) (hg : ∀ s ∈ G₀, uncolored I T₀ s) :
    Pulse.Usable I T₀ G₀ ports 𝒯 ℓ base parts F₀ Z₀ :=
  ⟨r.shows,fun i _ => (ht.at_link (ℓ := ℓ) (Z₀ := Z₀) i.val).2,hg,ins.distinct r env,
    fun i hi _ hq => ((ins.steps i hi).regions hq).1,ins.bits_clear r env⟩

theorem margins (i : ι) (hi : i ∈ Z₀) (k : 𝗩) :
    FarFrom T₀ (parts i) (𝗣 k) ∧ FarFrom T₀ (parts i) (𝗤 k) := by
  have hm := ends_only (ℓ := ℓ) (Z₀ := Z₀) r.shows r.front r.rear r.early r.late r.reads k.val.val
  exact ⟨(ins.steps i hi).far (ins.passes i hi) env.end₁ env.end₂ hm.1,
    (ins.steps i hi).far (ins.passes i hi) env.end₁ env.end₂ hm.2⟩

theorem isolates (hc : CrossFree δ T₀ 𝐑) (ha : Avoids δ T₀ 𝐑 𝗣 𝗤)
    (hs : singly (fun i => (ℓ i).s))
    (hp : ∀ z, ¬Photo.adjacent δ (p (!z)) (p z)) : guarded δ T₀ 𝐓 𝗣 𝗤 := by
  refine guarded_of (ins.no_cross r env hc) (avoids_join ha (ins.margins r env)) ?_
  intro i j
  exact r.spaces.control (cut_separate r.shows hp) hs i.val.property j.val.property

end Insertions

end Passage
end AH.Census.Group.Heat.Motion
