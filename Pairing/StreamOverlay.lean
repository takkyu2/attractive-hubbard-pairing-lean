module

public import Pairing.StreamAssemble
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disjoint occupation fields on the fixed clock and their superposition -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "ℛ" => finePins I T
local notation "d₀" => Fintype.card I

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}
local notation "ℛ₀" => finePins I T₀

variable {s₀ d₀' : Strip X I (side n)}

variable {layer : ι → Node X I (side n) → ℝ} {Z' : Finset ι}
def overlay (F : Node X I (side n) → ℝ) (layer : ι → Node X I (side n) → ℝ)
    (Z : Finset ι) (w : Node X I (side n)) := F w + ∑ i ∈ Z, layer i w

local notation "𝓞" => overlay F₀ layer Z
local notation "𝓞₂" => overlay F₀ layer (insert o Z)
local notation "𝓣" => paint I T₀ 𝓞
local notation "𝓣₂" => paint I T₀ 𝓞₂

structure Clear (I : Type) [Fintype I] (T : Record X (side n)) (F : Node X I (side n) → ℝ)
    (layer : ι → Node X I (side n) → ℝ) (Z : Finset ι) : Prop where
  background : physical I T F
  paths : ∀ i ∈ Z, physical I T (layer i)
  free : ∀ i ∈ Z, ∀ u x p, atPin (finePins I T) u x p → layer i (u,x) ≠ 0 → F (u,x) = 0
  apart : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ∀ u x p, atPin (finePins I T) u x p →
    layer i (u,x) ≠ 0 → layer j (u,x) = 0

theorem Clear.restrict (h : Clear I T₀ F₀ layer Z) (hs : Z' ⊆ Z) :
    Clear I T₀ F₀ layer Z' :=
  ⟨h.background,fun i hi => h.paths i (hs hi),fun i hi => h.free i (hs hi),
    fun i hi j hj => h.apart i (hs hi) j (hs hj)⟩

theorem Clear.bits (h : Clear I T₀ F₀ layer Z) : physical I T₀ 𝓞 := by
  intro u x p hp
  by_cases hh : ∃ i ∈ Z, layer i (u,x) ≠ 0
  · obtain ⟨i,hi,hn⟩ := hh
    have he := h.free _ hi _ _ _ hp hn
    rw [overlay,he,zero_add,sum_eq_single_of_mem i hi
      (fun j hj hn' => h.apart i hi j hj hn'.symm u x p hp hn)]
    exact h.paths i hi u x p hp
  push Not at hh
  rw [overlay,sum_eq_zero hh,add_zero]
  exact h.background u x p hp

omit [AddCommGroup X] in
theorem overlay_step (hi : o ∉ Z) : 𝓞₂ w₀ = 𝓞 w₀ + layer o w₀ := by
  rw [overlay,overlay,sum_insert hi]
  ring

omit [AddCommGroup X] in
theorem net : gradient 𝓞 s = gradient F₀ s + ∑ i ∈ Z, gradient (layer i) s := by
  simp only [gradient,overlay,sum_sub_distrib]
  ring

theorem region (hi : o ∉ Z)
    (he : ∀ u x p, atPin ℛ₀ u x p → layer o (u,x) ≠ 0 → χ (u,x) = 0) :
    changesIn I 𝓣 𝓣₂ χ := by
  intro i x p hp hn
  obtain ⟨q,hq⟩ := (paint_clock (F₀ := 𝓞) i x).mpr ⟨p,hp⟩
  apply he _ _ q ((fine_some I _).mpr ⟨i,rfl,hq⟩)
  intro he'
  apply hn
  simp only [paint,hq,Option.map_some] at hp ⊢
  rwa [overlay_step hi,he',add_zero]

end Pulse
end AH.Census.Group
