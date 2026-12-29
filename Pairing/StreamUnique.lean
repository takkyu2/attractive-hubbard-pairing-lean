module

public import Pairing.StreamRead
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The set of ordinary moves and both unpaired endpoint sets are intrinsic to the pins -/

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
local notation "𝓙" => forced (κ := κ) T G V

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

variable {s₀ d₀' : Strip X I (side n)}

variable {layer : ι → Node X I (side n) → ℝ} {Z' : Finset ι}

variable {G' : Finset (Strip X I (side n))}
local notation "𝓙₁" => guarded δ T V a f
local notation "𝓙₃" => guarded δ T V' a' f'

theorem guarded.copy (hg : guarded δ T₀ V a f) (hs : sameClock T₀ T) : 𝓙₁ :=
  fun _ _ _ _ _ _ hi hj he => shift_unlinkable hs (hg _ _ _ _ _ _ hi hj he)

theorem openHop.copy (hg : openHop δ T₀ z) (hs : sameClock T₀ T) : openHop δ T z := by
  obtain ⟨x,y,rfl,he,hn⟩ := hg
  exact ⟨x,y,rfl,he,fun h => hn (shift_unlinkable hs.swap h)⟩

namespace Assembly

variable (g : Assembly T G V a f) (g' : Assembly T G' V' a' f')
include g g'

theorem subset (hg : 𝓙₃) (h₁ : ∀ z ∈ V, openHop δ T z)
    (h₂ : ∀ z ∈ V, ∀ s, z.leg s → s ∈ G') :
    V ⊆ V' :=
  fun z hz => (g'.identify hg (h₁ _ hz) (h₂ _ hz)).mpr (g.valid (.inl ⟨z,hz⟩))

omit g' in
theorem known (h : Assembly T G V' a' f') (hg : 𝓙₁) (hg' : guarded δ T V' a' f')
    (h₁ : ∀ z ∈ V, openHop δ T z) (h₂ : ∀ z ∈ V', openHop δ T z) :
    V = V' :=
  Subset.antisymm (g.subset h hg' h₁ fun z hz => g.within (.inl ⟨z,hz⟩))
    (h.subset g hg h₂ fun z hz => h.within (.inl ⟨z,hz⟩))

omit g' in
theorem lost (h : Assembly T G V a' f') : Set.range f ⊆ Set.range f' := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,x,hx⟩ := h.sink (g.within (.inr i) (f i) (.inr rfl))
    (g.valid (.inr i)).2.1
  rcases j with j|j
  · have he := g.single (.inl j) (.inr i) (f i)
      (by change j.val = _ at hx; simp only [live,hx]; exact .inr rfl) (.inr rfl)
    contradiction
  exact ⟨j,(Placed.move.inj hx).2⟩

omit g' in
theorem gained (h : Assembly T G V a' f') : Set.range a ⊆ Set.range a' := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,x,hx⟩ := h.source (g.within (.inr i) (a i) (.inl rfl)) (g.valid (.inr i)).1
  rcases j with j|j
  · have he := g.single (.inl j) (.inr i) (a i)
      (by change j.val = _ at hx; simp only [live,hx]; exact .inl rfl) (.inl rfl)
    contradiction
  exact ⟨j,(Placed.move.inj hx).1⟩

end Assembly

end Pulse
end AH.Census.Group
