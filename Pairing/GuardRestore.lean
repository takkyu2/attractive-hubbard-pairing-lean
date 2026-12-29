module

public import Pairing.GuardLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Constructing a new electronic assembly from the fixed background balance -/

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
local notation "𝓐" => Pulse.Jump j S T b'₀ c' d'₀ h i' v₀

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝔹" => copy a A δ T₀ S t β x w z V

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
local notation "𝓖₀" => guarded δ T₀ 𝐓 𝗣 𝗤

open Wick.Clock.ArrayCore
variable {r₀ : ι ≃ Ξ} {cut₀ : ι → Option Bool}
local notation "𝔹₃" => Fixed δ T₀ t U μ β G₀ base ports L
local notation "𝗙" => overlay F₀ 𝐑₀ Z₀
local notation "𝗧" => paint I T₀ 𝗙
local notation "𝓐₀" => InteriorMove δ t U μ β T₀ 𝗧 G₀ 𝐓 𝖣 𝗣 𝗤 L
local notation "𝗹" => Fibre.line r₀ cut₀

local notation "𝕀₀" => InitialLaw G₀ base ports F₀

namespace Insertions
variable (ins : Insertions δ T₀ A A' S S' τ τ' α γ p ℓ track parts τ₀ τ₁ τ₂ Z₀)
    (r : Strips T₀ A A' S S' L τ₀ τ₁ τ₂ α γ p ports)
    (env : Surroundings δ T₀ A A' τ τ' F₀ base)
include ins r env

variable [Fintype ι] [Fintype Ξ]

set_option maxHeartbeats 1000000 in
theorem build (fix : 𝔹₃) (hd : Simple δ) (hs : singly cut₀) (hl : ℓ = 𝗹)
    (hp : ∀ z, ¬Photo.adjacent δ (p (!z)) (p z))
    (hb : 𝕀₀) (hi : ∀ i ∈ Z₀, packIn G₀ (parts i))
    (hq : ∀ i ∈ Z₀, ratesIn δ T₀ t U μ β (parts i)) :
    𝓐₀ := by
  have ht := fix.cover r.shows
  have hu := ins.usable r env ht fix.gaps
  have hg : 𝓖₀ := by
    refine ins.isolates r env fix.separate ?_ ?_ hp
    · exact fun q hq i => fix.away (ℓ := ℓ) (Z₀ := Z₀) q hq i.val.val
    rw [hl]; exact hs
  have he : ∀ i, (𝖣).col i ∈ covered G₀ → (𝖣).row i ∈ covered G₀ :=
    fun i _ => (ht.at_link (ℓ := ℓ) (Z₀ := Z₀) i.val).1
  have hh : ∀ z, ports.gain z ≠ ports.loss z :=
    fun z he => cut_separate r.shows hp z (.inl (congrArg Span.site he))
  have hv := hu.providers (fix.keep_all hi) he hd
    (fun _ hq => (ins.regions fix hq).2) (fun _ hq => (ins.regions fix hq).1)
    (fix.rates hq) hg (selected_links r.spaces.planes hs hh hl)
  exact hu.assemble hv (fun _ h => hb.has hl h) hg
    (fun i => small_block fix.size (hv.within i)) (fix.rates hq)

end Insertions

end Passage
end AH.Census.Group.Heat.Motion
