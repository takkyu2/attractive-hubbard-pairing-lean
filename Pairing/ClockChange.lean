module

public import Pairing.ClockWatch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Only sites on the new path can change a pin -/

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
local notation "B₀" => beforeBin A δ x w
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
local notation "𝐽" => site δ b₀ x w

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}
local notation "𝓞" => overlay F₀ layer Z₀
local notation "𝚻" => paint I T₀ 𝓞

local notation "𝐖" => Watch T₀ A φ δ x w

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}
local notation "𝓞₁" => overlay F₀ layer (insert o Z₀)
local notation "𝚻₁" => paint I T₀ 𝓞₁
local notation "𝖮" => Watch T₀ A (layer o) δ x w
local notation "𝐼₀" => Field.Interior j δ F c₀
local notation "𝓒₃" => Photo.switched 𝚻 𝚻₁ x₀ u₀

theorem changed (hi : o ∉ Z₀) (hs : 𝓒₃) : layer o 𝓧 ≠ 0 := by
  obtain ⟨p,hp,hh⟩ := hs
  obtain ⟨q,hq⟩ := (paint_clock (F₀ := 𝓞) (I := I) _ _).mpr ⟨p,hp⟩
  intro h
  apply hh
  simp only [paint,hq,Option.map_some] at hp ⊢
  rwa [overlay_step hi,h,add_zero]

omit [Fintype X] [Fintype I] in
theorem tests (h : ∀ k, W (𝐽 k)) (hd : Injective b₀) (b : B) :
    W (B₀ b) ∧ W (B₀ b + direction δ (w b)) := by
  have h₁ := h (b₀ b+1)
  rw [site_step hd,as_bin] at h₁
  exact ⟨by rw [← as_bin]; exact h _,h₁⟩

theorem Watch.kept (h : 𝐖) (r : R₀) (hu : ξ₀ ∈ S) (hs : φ 𝓧 ≠ 0)
    (hv : ∀ k, W (𝐽 k)) : W x₀ := by
  obtain ⟨b,i,hi,rfl⟩ := r.member hu
  have hh := tests hv (rank_first r) b
  rcases h.either b i x₀ hi with he|he <;> rw [he,Wire.pin] at hs
  · exact (show x₀ = _ from of_not_not fun he => hs (ite_eq_right he)) ▸ hh.1
  exact (show x₀ = _ from of_not_not fun he => hs (ite_eq_right he)) ▸ hh.2

omit [Nonempty J] in
theorem Watch.inspects (h : 𝖮) (r : R₀) (hi : o ∉ Z₀) (hv : ∀ k, 𝐼₀ (𝐽 k)) :
    Photo.inspects j δ F c₀ S 𝚻 𝚻₁ :=
  fun _ _ hu hs => h.kept r hu (changed hi hs) hv

theorem Follows.localized {pool : Finset X} (h : Follows S S' δ x v (layer o))
    (h₁ : Watch T₀ A (layer o) δ x v.1.2.2.1) (h₂ : Watch T₀ A' (layer o) δ v.1.2.1 v.1.2.2.2)
    (r : R₀) (r' : R₂) (hi : o ∉ Z₀)
    (ha : ∀ k y, Photo.adjacent δ (site δ b₀ x v.1.2.2.1 k) y → y ∈ pool)
    (hb : ∀ k y, Photo.adjacent δ (site δ δ₁ v.1.2.1 v.1.2.2.2 k) y → y ∈ pool) :
    Photo.localized δ 𝚻 𝚻₁ (S ∪ S') pool := by
  intro x₀ u₀ hs
  have hn := changed hi hs
  by_cases hu : Wire.zIndex n u₀ ∈ S
  · exact ⟨mem_union_left _ hu,h₁.kept (W := fun z => ∀ y, Photo.adjacent δ z y → y ∈ pool) r hu hn ha⟩
  by_cases hv : Wire.zIndex n u₀ ∈ S'
  · exact ⟨mem_union_right _ hv,h₂.kept (W := fun z => ∀ y, Photo.adjacent δ z y → y ∈ pool) r' hv hn hb⟩
  exact (hn (h.outside _ _ hu hv)).elim

end Passage
end AH.Census.Group.Heat.Motion
