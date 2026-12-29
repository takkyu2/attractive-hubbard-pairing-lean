module

public import Pairing.ShieldPin
public import Pairing.ShieldMask
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose the local inventory by a ball around the inserted name -/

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
local notation "a₀" => M.a i l

variable [Fintype ι] [Fintype Y]
local notation "h₁₁" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ (insert i S)

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)
local notation "𝔽" => g.parts ℓ f₀
local notation "𝔸" => joinMoves base₀ 𝔽 S

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}
local notation "𝖠" => Socket.links C₀ ℓ S

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐓" => Socket.links 𝐄 ℓ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

local notation "𝓘" => blankEnds I T τ₁ τ₂

local notation "𝔓" => insert i S
local notation "𝔊" => joinMoves base₀ 𝔽 𝔓
local notation "𝔑" => Socket.links 𝐄 ℓ 𝔓

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N
local notation "𝑉" => Socket.viable M.weight ℓ

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙜" => (π (M.x i))

local notation "𝔲" => (stock₀.filter fun s => ρ 𝙜 (π (Span.site s)) ≤ r₂)
local notation "𝔳" => spanOf stock₀ 𝔲 𝔸 𝖠
local notation "𝔴" => ClosedHere 𝔳 𝔸 𝐓
local notation "𝔵" => ClosedHere 𝔳 𝔊 𝔑
local notation "𝔭" => packIn 𝔳 (𝔽 i)

omit [Fintype J] [Fintype J']

theorem core_ports (hc : 𝐏) (a : 𝐵) (hv : 𝑉) (hr : r₁ ≤ r₂) : (∀ s, Socket.owns C₀ id ℓ i s → s ∈ 𝔲) := by
  have hh := hc.fix.includes
  intro s hs
  have h₁ : s ∈ stock₀ ∧ C₀.owns Span.site ℓ i s.site := by
    rcases hs with rfl|rfl|⟨hn,rfl|rfl⟩
    · exact ⟨hh.1 _,.inl rfl⟩
    · exact ⟨hh.2.1 _,.inr (.inl rfl)⟩
    · exact ⟨hh.2.2.1 _,.inr (.inr ⟨hn,.inl rfl⟩)⟩
    exact ⟨hh.2.2.2 _,.inr (.inr ⟨hn,.inr rfl⟩)⟩
  exact mem_filter.mpr ⟨h₁.1,(near_ports hc a hv i _ h₁.2).trans hr⟩

set_option maxHeartbeats 950000 in
theorem core (hc : 𝐏) (a : 𝐵) (hv : 𝑉) (hw : singly w) (hf : h₁₁) (hb : 𝓘)
    (hr : r₁ ≤ r₂) : 𝔳 ⊆ stock₀ ∧ 𝔴 ∧ 𝔵 ∧ 𝔭 ∧ (∀ s ∈ 𝔳, ρ 𝙜 (π (Span.site s)) ≤ r₂+(2*r₁+1)) := by
  have hs : 𝔲 ⊆ stock₀ := filter_subset ..
  have hm := mem_insert_self i S
  have hk : packIn 𝔲 (𝔽 i) := fun q hq s ha => mem_filter.mpr
    ⟨g.packed hc hf i hm q hq s ha,(g.near_insert hc a hf hm hq ha).trans hr⟩
  have hf₀ := hf.sub (subset_insert i S)
  have hh := g.both hc hw hf₀ hb hs (core_ports hc a hv hr) hk
  have hl : (∀ s ∈ 𝔲, ρ 𝙜 (π (Span.site s)) ≤ r₂) := fun _ hh => (mem_filter.mp hh).2
  exact ⟨span_sub,hh.1,hh.2,fun q hq s ha => span_base hs (hk _ hq _ ha),
    g.span_radius hc a hv hw hf₀ hs hl⟩

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
