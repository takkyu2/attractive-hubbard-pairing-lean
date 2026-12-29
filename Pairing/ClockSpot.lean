module

public import Pairing.ClockBits
public import Pairing.SoloExtent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both pre-move and post-move tests cover every sampled location -/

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
local notation "ξ₀" => Wire.zIndex n u₀

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

local notation "𝓑" => clear δ b₀ x y w u₁
local notation "𝐸" => ({d b,d b + 1} : Finset ℕ)
local notation "𝐸₀" => ({Bin.first (A b),Bin.first (A b) + 1} : Finset ℕ)
local notation "𝐽" => site δ b₀ x w

omit [Fintype I] [Fintype X] [AddCommGroup X] in
theorem rank_first (r : R₀) : Injective b₀ := by
  intro b b' he
  have hne : (A b).stage 0 = (A b').stage 0 := Fin.ext he
  have hn (i : B) : 0 < (A i).len := by have := r.long i; have := r.pos; omega
  have h₁ : Wire.zIndex n ((A b).stage 0) ∈ (A b).indices := by
    simpa [Bin.stage] using (A b).slot_mem (hn b)
  have h₂ : Wire.zIndex n ((A b').stage 0) ∈ (A b').indices := by
    simpa [Bin.stage] using (A b').slot_mem (hn b')
  rw [hne] at h₁
  exact of_not_not fun h => disjoint_left.mp (r.fill.1.dis _ _ h) h₁ h₂

omit [Fintype I] [Fintype X]

theorem spot_in (r : R₀) (z : Slots A w)
    (hu : (A b).first ≤ u₀.val) (hv : u₀.val < (A b).stop) :
    ∃ k ∈ 𝐸₀, location A δ x w z u₀ = 𝐽 k := by
  rw [spot r z hu hv]
  split
  · refine ⟨(A b).first + 1,by simp,?_⟩
    exact (by rw [site_step (rank_first r),as_bin])
  exact ⟨(A b).first,by simp,by rw [← as_bin]; rfl⟩

theorem fixed_step (hd : Injective d) (hn : w b = none) (hk : k ∈ 𝐸) :
    site δ d x w k = site δ d x w (d b) := by
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · rfl
  rw [site_step hd,hn]; simp [direction,trail]

theorem clear.several (hc : clear δ d x y w u₁) (hd : Injective d)
    (hk : k ∈ 𝐸) (hl : m ∈ 𝐸) : site δ d x w k ≠ site δ d y u₁ m := by
  by_cases h₁ : w b = none
  · rw [fixed_step hd h₁ hk,← fixed_step hd h₁ hl]
    exact hc.1 m
  by_cases h₂ : u₁ b = none
  · rw [fixed_step hd h₂ hl,← fixed_step hd h₂ hk]
    exact hc.1 k
  exact (hc.2 b h₁ h₂ k hk m hl).1

theorem clear.stamps (hc : 𝓑) (r : R₀) (hu : ξ₀ ∈ S) (z : Slots A w) (z₁ : Slots A u₁) :
    location A δ x w z u₀ ≠ location A δ y u₁ z₁ u₀ := by
  obtain ⟨b,l,hl,he⟩ := r.member hu
  have hb := r.where_in (i := b) hl
  rw [he] at hb
  obtain ⟨k,hk,hx⟩ := spot_in (x := x) (δ := δ) r z hb.1 hb.2
  obtain ⟨m,hm,hy⟩ := spot_in (x := y) (δ := δ) r z₁ hb.1 hb.2
  rw [hx,hy]
  exact hc.several (rank_first r) hk hm

end Passage
end AH.Census.Group.Heat.Motion
