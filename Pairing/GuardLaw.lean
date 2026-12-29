module

public import Pairing.GuardFixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single background conservation law independent of which labels will be assigned -/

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
local notation "𝓛" => Lead T' (A b) x₀ i

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝐭" => Sweep.Panel.track T₀
local notation "𝔸" => Pulse.Jump j S T b'₀ c' d'₀ h i' q₀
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
local notation "𝓛₁" => Pulse.Usable I T₀ G₀ ports 𝒯 ℓ base parts F₀ Z₀
local notation "𝗪" => Insertions δ T₀ A A' S S' τ τ' α γ p ℓ track parts τ₀ τ₁ τ₂ Z₀

local notation "𝗩" => Included 𝖣 G₀
local notation "𝗣" => (fun i : 𝗩 => Ends.row 𝖠 (Subtype.val i))
local notation "𝗤" => (fun i : 𝗩 => Ends.col 𝖠 (Subtype.val i))

open Wick.Clock.ArrayCore
variable {r₀ : ι ≃ Ξ} {cut₀ : ι → Option Bool}
local notation "𝔹₃" => Fixed δ T₀ t U μ β G₀ base ports L
local notation "𝗙" => overlay F₀ 𝐑₀ Z₀
local notation "𝗧" => paint I T₀ 𝗙
local notation "𝗹" => Fibre.line r₀ cut₀

local notation "𝔸₀" => Socket.links ports ℓ ∅

omit [AddCommGroup X] in
theorem small_block (hm : ∀ s ∈ G₀, (𝐭 s).card ≤ 2*L)
    (hh : ∀ s, q₀.leg s → s ∈ G₀) :
    (foot I T₀ q₀).card ≤ 4*L := by
  cases q₀ with
  | quiet s p =>
    rw [quiet_foot]
    exact card_image_le.trans ((hm _ (hh _ rfl)).trans (by omega))
  | move s d =>
    rw [move_foot,quiet_foot,quiet_foot]
    have h₁ := hm s (hh _ (.inl rfl))
    have h₂ := hm d (hh _ (.inr rfl))
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))

variable [Fintype ι] [Fintype Ξ]

def InitialLaw (G : Finset (Strip X I (side n))) (base : Finset (Block X I n))
    (ports : Socket ι Ξ (Strip X I (side n))) (F : Node X I (side n) → ℝ) :=
  ∀ s ∈ G, gradient F s = (∑ z ∈ base, Pulse.incidence s z) +
    ((∑ y, Pulse.unit s (ports.late y)) - ∑ i, Pulse.unit s (ports.early i))

theorem initial_law (hu : 𝓛₁) (hl : ℓ = 𝗹)
    (ha : Assembly 𝗧 G₀ 𝐓 𝗣 𝗤) :
    InitialLaw G₀ base ports F₀ := by
  subst ℓ
  intro s hs
  rw [hu.remove ha hs,base_net]

omit [AddCommGroup X] in
theorem InitialLaw.has (h : InitialLaw G₀ base ports F₀) (hl : ℓ = 𝗹) (hs : s₀ ∈ G₀) :
    gradient F₀ s₀ = Pulse.balance base (Ends.row 𝔸₀) (Ends.col 𝔸₀) s₀ := by
  subst ℓ
  rw [base_net,h _ hs]

omit [Fintype ι] [Fintype Ξ] in
theorem Insertions.regions (ins : 𝗪) (fix : 𝔹₃) (hq : q₀ ∈ 𝐓) :
    Common I T₀ q₀ ∧ nextTo δ q₀.upper.site q₀.lower.site := by
  obtain ⟨ha,hb⟩ := trim_mem.mp hq
  rcases mem_union.mp ha with ha|ha
  · exact fix.known _ (trim_mem.mpr ⟨ha,hb⟩)
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp ha
  exact (ins.steps i hi).regions hv

end Passage
end AH.Census.Group.Heat.Motion
