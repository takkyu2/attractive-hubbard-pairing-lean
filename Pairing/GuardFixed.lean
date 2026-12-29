module

public import Pairing.GuardLayer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local hypotheses on the fixed background and a test for the two legs of an inserted move -/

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
local notation "𝒦" => Sockets I T₀ ports 𝒯

variable {u₃ : Node X I (side n)}

local notation "𝖽" => Socket.down ports ℓ Z₀
local notation "𝗎" => Socket.up ports ℓ Z₀

variable {G₀ : Finset (Strip X I (side n))}
local notation "𝐔" => joinMoves base parts Z₀
local notation "𝐓" => Pulse.trim G₀ 𝐔
local notation "𝐑" => Pulse.trim G₀ base

open Wick.Clock.ArrayCore
variable {r₀ : ι ≃ Ξ} {cut₀ : ι → Option Bool}

def ratesIn (δ : I → X) (T : Record X (side n)) (t U μ β : ℝ)
    (V : Finset (Block X I n)) :=
  ∀ q ∈ V, Piece.regular ((dilate t U)^51) (q.tile (lines δ t U μ β T))

def packIn (G : Finset (Strip X I (side n))) (V : Finset (Block X I n)) :=
  ∀ q ∈ V, ∀ s, q.leg s → s ∈ G

structure Fixed (δ : I → X) (T : Record X (side n)) (t U μ β : ℝ)
    (G : Finset (Strip X I (side n))) (base : Finset (Block X I n))
    (ports : Socket ι Ξ (Strip X I (side n))) (L : ℕ) : Prop where
  gaps : ∀ s ∈ G, uncolored I T s
  size : ∀ s ∈ G, (Sweep.Panel.track T s).card ≤ 2*L
  includes : AllPorts ports (fun s => s ∈ G)
  complete : retained G base
  known : ∀ q ∈ Pulse.trim G base, Common I T q ∧ nextTo δ q.upper.site q.lower.site
  rate : ratesIn δ T t U μ β (Pulse.trim G base)
  separate : CrossFree δ T (Pulse.trim G base)
  entry : ∀ q ∈ Pulse.trim G base, ∀ i, unlinkable δ T q.upper (ports.early i)
  exit : ∀ q ∈ Pulse.trim G base, ∀ y, unlinkable δ T (ports.late y) q.lower
  opens : ∀ q ∈ Pulse.trim G base, ∀ b, unlinkable δ T q.upper (ports.loss b) ∧
    unlinkable δ T (ports.gain b) q.lower

theorem Fixed.away (a₀ : Fixed δ T₀ t U μ β G₀ base ports L) (q : Block X I n)
    (hq : q ∈ 𝐑) (i : ι) :
    unlinkable δ T₀ q.upper (𝖽 i) ∧ unlinkable δ T₀ (𝗎 i) q.lower := by
  rw [Socket.up,Socket.down]
  by_cases hi : i ∈ Z₀
  · rw [ite_eq_left hi,ite_eq_left hi]
    exact a₀.opens _ hq _
  rw [ite_eq_right hi,ite_eq_right hi]
  exact ⟨a₀.entry _ hq _,a₀.exit _ hq _⟩

theorem Fixed.cover (a₀ : Fixed δ T₀ t U μ β G₀ base ports L) (h : 𝒦) :
    AllPorts 𝒯 (fun u => u ∈ covered G₀) :=
  ⟨fun i => ((h.early i).iff a₀.gaps).mpr (a₀.includes.1 i),
    fun j => ((h.late j).iff a₀.gaps).mpr (a₀.includes.2.1 j),
    fun b => ((h.gain b).iff a₀.gaps).mpr (a₀.includes.2.2.1 b),
    fun b => ((h.loss b).iff a₀.gaps).mpr (a₀.includes.2.2.2 b)⟩

theorem Fixed.keep_all (a₀ : Fixed δ T₀ t U μ β G₀ base ports L)
    (hv : ∀ i ∈ Z₀, packIn G₀ (parts i)) : retained G₀ 𝐔 := by
  intro q hq s hs hl d hd
  rcases mem_union.mp hq with hb|hb
  · exact a₀.complete _ hb _ hs hl _ hd
  obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp hb
  exact hv i hi _ hv' d hd

theorem Fixed.rates (a₀ : Fixed δ T₀ t U μ β G₀ base ports L)
    (hv : ∀ i ∈ Z₀, ratesIn δ T₀ t U μ β (parts i)) : ratesIn δ T₀ t U μ β 𝐓 := by
  intro q hq
  obtain ⟨ha,hb⟩ := trim_mem.mp hq
  rcases mem_union.mp ha with ha|ha
  · exact a₀.rate _ (trim_mem.mpr ⟨ha,hb⟩)
  obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp ha
  exact hv i hi _ hv'

end Passage
end AH.Census.Group.Heat.Motion
