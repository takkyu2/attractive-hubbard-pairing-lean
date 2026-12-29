module

public import Pairing.GuardAcross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time-plane separation and the remaining spatial test for the physical opening -/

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
local notation "R₀" => Ribbon S A L

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "R₂" => Ribbon S' A' L
local notation "𝓘" => Within X I S τ₀ τ₁
local notation "𝓙" => Within X I S' τ₁ τ₂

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
local notation "𝔜" => seenEnds T₀ A A' α γ p

local notation "𝖽" => Socket.down ports ℓ Z₀
local notation "𝗎" => Socket.up ports ℓ Z₀

theorem spaced (hg : 𝒦) (r : R₀) (r' : R₂) (h₀ : 𝓘) (h₁ : 𝓙)
    (hb : twoBins A) (hb' : twoBins A') (ho : 𝔜) (hx : Injective α) (hy : Injective γ) :
    Spaced T₀ ports := by
  have ha (i : ι) := ho (α i) (.inl ⟨i,rfl⟩)
  have hd (y : Ξ) := ho (γ y) (.inr (.inl ⟨y,rfl⟩))
  have hp (z : Bool) := ho (p z) (.inr (.inr ⟨z,rfl⟩))
  have h₁₁ (i : ι) (y : Ξ) := separator (hg.early i) (hg.late y) r h₀ hb
    (ha i).1 (hd y).1 le_rfl h₁.ordered
  have h₁₂ (i : ι) (z : Bool) := separator (hg.early i) (hg.gain z) r h₀ hb
    (ha i).1 (hp (!z)).1 le_rfl le_rfl
  have h₁₃ (i : ι) (z : Bool) := separator (hg.early i) (hg.loss z) r h₀ hb
    (ha i).1 (hp z).1 le_rfl le_rfl
  have h₂₂ (y : Ξ) (z : Bool) := separator (hg.gain z) (hg.late y) r' h₁ hb'
    (hp (!z)).2 (hd y).2 le_rfl le_rfl
  have h₂₃ (y : Ξ) (z : Bool) := separator (hg.loss z) (hg.late y) r' h₁ hb'
    (hp z).2 (hd y).2 le_rfl le_rfl
  exact ⟨⟨⟨fun i j h => hx (same_pin (hg.early i) (hg.early j) h),
    fun i j h => hy (same_pin (hg.late i) (hg.late j) h),
    fun i z => different (h₁₃ i z),fun y z => (different (h₂₂ y z)).symm⟩,
    fun i y => different (h₁₁ i y),fun i z => different (h₁₂ i z),
    fun y z => (different (h₂₃ y z)).symm⟩,
    fun i y => different_times (hg.early i).1 (hg.late y).1 (h₁₁ i y),
    fun i z => different_times (hg.early i).1 (hg.gain z).1 (h₁₂ i z),
    fun y z => (different_times (hg.loss z).1 (hg.late y).1 (h₂₃ y z)).symm⟩

theorem loss_injective (hg : 𝒦) (hp : Injective p) : Injective ports.loss :=
  fun i j h => hp (same_pin (hg.loss i) (hg.loss j) h)

theorem cut_separate (hg : 𝒦) (hp : ∀ z, ¬Photo.adjacent δ (p (!z)) (p z)) (b : Bool) :
    ¬Photo.adjacent δ (ports.gain b).site (ports.loss b).site := by
  rw [(holds_iff.mp (hg.gain b).2).1,(holds_iff.mp (hg.loss b).2).1]
  exact hp b

theorem Spaced.control (h : Spaced T₀ ports)
    (hp : ∀ z, ¬Photo.adjacent δ (ports.gain z).site (ports.loss z).site)
    (hs : singly (fun i => (ℓ i).s)) (hi : Socket.needed ℓ Z₀ o) (hj : Socket.needed ℓ Z₀ o') :
    unlinkable δ T₀ (𝗎 o) (𝖽 o') := by
  rw [Socket.up,Socket.down]
  by_cases ha : o ∈ Z₀
  · rw [ite_eq_left ha]
    by_cases hb : o' ∈ Z₀
    · rw [ite_eq_left hb]
      have he : o = o' :=
        singly.unique hs ((Socket.uses ha).mp hi) ((Socket.uses hb).mp hj)
      subst o'
      exact .inr (hp _)
    rw [ite_eq_right hb]
    exact .inl (h.first _ _).symm
  rw [ite_eq_right ha]
  by_cases hb : o' ∈ Z₀
  · rw [ite_eq_left hb]
    exact .inl (h.last _ _)
  rw [ite_eq_right hb]
  exact .inl (h.full _ _).symm

end Passage
end AH.Census.Group.Heat.Motion
