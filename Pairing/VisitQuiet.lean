module

public import Pairing.ClockPanel
public import Pairing.WindowRules
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Only names with a nearby origin can add moving bins to a fixed group of sites -/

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
local notation "R₀" => Ribbon S A L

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

variable {Ω₀ : Type} {π : X → Ω₀} {ρ : Ω₀ → Ω₀ → ℕ} {o₀ : Ω₀}
  {r₀ r₁ r₂ r₃ K₀ : ℕ} {home : ι → Ω₀}
local notation "𝒁" => (univ.filter fun i => ρ o₀ (home i) ≤ r₀+r₁)
local notation "𝒜" => (filter (fun i => ρ o₀ (home i) ≤ r₀+r₁) Z₀)
local notation "𝒰" => (fun i => univ.filter fun b => words i b ≠ none)

variable [Fintype ι]

omit [Nonempty J] in
theorem few_noisy (hm : Veil.Measure ρ) (r : R₀)
    (hw : (∀ i ∈ Z₀, Watch T₀ A (layer i) δ (α i) (words i)))
    (hs : (∀ i ∈ Z₀, ∀ k, ρ (home i) (π (site δ b₀ (α i) (words i) k)) ≤ r₁)) (hn : (∀ i ∈ Z₀, jumps univ (words i) ≤ N))
    (hp : (∀ k, F k = c₀ → ρ o₀ (π (j k)) ≤ r₀)) (hg : (∀ b, b ∉ H₀ → ∀ k, F k = c₀ → SameAt T₀ (A b) F₀ (j k)))
    (ha : (𝒁).card ≤ r₂) (hk : H₀.card + r₂*N ≤ K) :
    ∃ H₁ : Finset B, Quiet j F c₀ T₀ A F₀ layer Z₀ H₁ ∧ H₁.card ≤ K := by
  have hl : 𝒜 ⊆ 𝒁 := fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  refine ⟨H₀ ∪ (𝒜).biUnion 𝒰,quiet hw ?_ ?_,?_⟩
  · exact fun b hb => hg b fun he => hb (mem_union.mpr (.inl he))
  · intro i hi b hb k hk' he
    have hv := tests (W := fun x => ρ (home i) (π x) ≤ r₁) (hs i hi) (rank_first r) b
    have hz : ρ (home i) (π (j k)) ≤ r₁ := by
      rcases he with he|he
      · rw [he]; exact hv.1
      rw [he]; exact hv.2
    have hd : ρ o₀ (home i) ≤ r₀+r₁ :=
      (hm.tri _ (π (j k)) _).trans (Nat.add_le_add (hp k hk') ((hm.symm _ _).le.trans hz))
    exact mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨i,mem_filter.mpr ⟨hi,hd⟩,mem_filter.mpr ⟨mem_univ _,hb⟩⟩))
  refine (card_union_le ..).trans (le_trans (Nat.add_le_add_left ?_ _) hk)
  refine card_biUnion_le.trans ((sum_le_sum fun i hi => hn i (mem_filter.mp hi).1).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card hl).trans ha)

end Passage
end AH.Census.Group.Heat.Motion
