module

public import Pairing.ClockQuiet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Static price of inserting one path from the physical observations alone -/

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

local notation "𝓒" => copy a A δ T' S t β x w z V
variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "b₀" => (fun b => Bin.first (A b))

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
local notation "𝓞" => overlay F₀ layer Z₀
local notation "𝚻" => paint I T₀ 𝓞
local notation "𝖲" => Samples T₀ A F₀ field

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}
local notation "𝓞₁" => overlay F₀ layer (insert o Z₀)
local notation "𝚻₁" => paint I T₀ 𝓞₁
local notation "𝐼₀" => Field.Interior j δ F c₀
local notation "𝓒₂" => Clear I T₀ F₀ layer (insert o Z₀)

variable {K' R : ℕ} {E D₀ ν : ℝ}
local notation "𝓿" => (fun i => trail δ b₀ (α i) (words i))
local notation "𝐷" => Quiet j F c₀ T₀ A F₀ layer Z₀ H₀
local notation "𝐷₁" => Quiet j F c₀ T₀ A F₀ layer (insert o Z₀) H₀
local notation "𝐷₂" => Photo.Setting δ F S A K L h R t U β ν η E D₀
local notation "𝐷₃" => Prepared j δ F c₀ S A T₀ K' L h t U β η

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {M M' : GibbsTrace.SqR (Node X I (side n))}
local notation "𝖬" => Photo.Matched δ 𝚻 𝚻₁ M M' blocks blocks' L
local notation "𝖥" => Photo.film δ 𝚻 𝚻₁ blocks blocks'
local notation "𝖼" => chem (Fintype.card I) t U ν
local notation "𝖾" => binError (Fintype.card I) R K E η
local notation "𝖻" => Field.cost δ ν u field 𝓿 o Z₀
local notation "𝖽" => site δ b₀ (α o) (words o)

omit [Nonempty J] in
theorem panel [Fintype J] (a₀ : 𝐷₂) (hp : 𝐷₃) (hq : 𝐷₁) (hk : H₀.card ≤ K)
    (hc : 𝓒₂) (hw : ∀ i ∈ insert o Z₀, Watch T₀ A (layer i) δ (α i) (words i))
    (hg : 𝖲) (hm : 𝖬) (hi : o ∉ Z₀) (hx : ∀ k, 𝐼₀ (𝖽 k))
    (hr : ∀ b, u b = duration (A b).indices (β*scale t U)) :
    Photo.Estimate δ 𝚻 𝚻₁ L 𝖥 S t U 𝖼 β 𝖻 (2*𝖾) := by
  have hs := subset_insert o Z₀
  have h₁ := sampled hp a₀.band (hc.restrict hs).bits hg
    (watched (fun i hi => hw i (hs hi)))
  have h₂ := sampled hp a₀.band hc.bits hg (watched hw)
  have he := (hw o (mem_insert_self ..)).inspects (F₀ := F₀) a₀.band hi hx
  refine a₀.single hp paint_clock hm he hk (H := H₀) ?_ hi (fun b => hx ((A b).first)) hr h₁ h₂
  intro b hb
  exact ⟨hq.stays a₀.band hs hc hb,hq.stays a₀.band (Subset.refl _) hc hb⟩

end Passage
end AH.Census.Group.Heat.Motion
