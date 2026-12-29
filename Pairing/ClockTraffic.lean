module

public import Pairing.ClockSpot
public import Pairing.Traffic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Occupations read at a common pin and tests for collisions with background motion -/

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
local notation "b₀" => (fun b => Bin.first (A b))
local notation "w₀" => location A δ x w z
local notation "R₀" => Ribbon S A L

local notation "𝓧" => (pinSlot X I u₀,x₀)

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
local notation "R₂" => Ribbon S' A' L
local notation "ξ₀" => Wire.zIndex n u₀

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

local notation "δ₁" => (fun b => Bin.first (A' b))
local notation "𝓗" => joint δ b₀ δ₁ x y (Sigma.fst v) (Sigma.fst v')

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}
local notation "𝐏" => finePins I T₀
local notation "𝐐" => atPin 𝐏 (pinSlot X I u₀) x₀ q
local notation "𝓣" => τ.allowed δ b₀ x w

theorem Follows.separate (h₁ : Follows S S' δ x v φ) (h₂ : Follows S S' δ y v' ψ)
    (h : 𝓗) (r : R₀) (r' : R₂) (hn : φ 𝓧 ≠ 0) : ψ 𝓧 = 0 := by
  by_cases hu : ξ₀ ∈ S
  · rw [h₁.first _ _ hu,Wire.pin] at hn
    rw [h₂.first _ _ hu,Wire.pin]
    apply ite_eq_right
    exact fun he => h.1.stamps r hu _ _ ((of_not_not fun ha => hn (ite_eq_right ha)).symm.trans he)
  by_cases hv : ξ₀ ∈ S'
  · rw [h₁.last _ _ hv,Wire.pin] at hn
    rw [h₂.last _ _ hv,Wire.pin]
    apply ite_eq_right
    exact fun he => h.2.stamps r' hv _ _ ((of_not_not fun ha => hn (ite_eq_right ha)).symm.trans he)
  exact h₂.outside _ _ hu hv

def Covers (T : Record X (side n)) (F : Node X I (side n) → ℝ)
    (τ : Traffic B X) (A : B → Bin n) :=
  ∀ b (u : Fin (side n)) x q, (A b).first ≤ u.val → u.val < (A b).stop →
    atPin (finePins I T) (pinSlot X I u) x q → F (pinSlot X I u,x) ≠ 0 →
    (∃ k ∈ ({(A b).first,(A b).first + 1} : Finset ℕ), τ.here k x = true) ∧
    (∀ k ∈ ({(A b).first,(A b).first + 1} : Finset ℕ), τ.here k x = true ∨ τ.wall b x)

theorem Covers.miss (h : Covers T₀ F₀ τ A) (r : R₀) (ha : 𝓣) (hu : ξ₀ ∈ S)
    (hp : 𝐐) (he : x₀ = w₀ u₀) : F₀ 𝓧 = 0 := by
  obtain ⟨b,l,hl,heq⟩ := r.member hu
  have hb := r.where_in (i := b) hl
  rw [heq] at hb
  obtain ⟨k,hk,hx⟩ := spot_in (x := x) (δ := δ) r z hb.1 hb.2
  have hsite := he.trans hx
  by_contra hn
  have hm := h b u₀ x₀ q hb.1 hb.2 hp hn
  by_cases hn' : w b = none
  · obtain ⟨l,hl,hv⟩ := hm.1
    rw [hsite,fixed_step (rank_first r) hn' hk,← fixed_step (rank_first r) hn' hl,ha.1] at hv
    contradiction
  have hv := hm.2 k hk
  rw [hsite,ha.1] at hv
  exact ha.2 b hn' k hk (hv.resolve_left (by decide))

end Passage
end AH.Census.Group.Heat.Motion
