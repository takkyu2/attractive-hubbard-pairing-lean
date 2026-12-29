module

public import Pairing.StreamNet
public import Pairing.PulseDistance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # How cross-charge separation precludes any reuse of an ordinary leg -/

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
local notation "𝓛" => live V a f

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

variable {s₀ d₀' : Strip X I (side n)}

variable {layer : ι → Node X I (side n) → ℝ} {Z' : Finset ι}

def guarded (δ : I → X) (T : Record X (side n)) (V : Finset (Block X I n))
    (a f : κ → Strip X I (side n)) :=
  ∀ i j s d s' d', live V a f i = .move s d → live V a f j = .move s' d' →
    i ≠ j ∨ i ∈ Set.range Sum.inr → unlinkable δ T s d'

def openHop (δ : I → X) (T : Record X (side n)) (z : Block X I n) :=
  ∃ s d, z = .move s d ∧ s ≠ d ∧ ¬ unlinkable δ T s d

structure DistinctEnds (a f : κ → Strip X I (side n)) : Prop where
  up : Function.Injective a
  down : Function.Injective f
  cross : ∀ i j, a i ≠ f j

theorem links_both (h : ¬ unlinkable δ T s d) :
    ¬ unlinkable δ T s s ∧ ¬ unlinkable δ T d d := by
  have hx : ¬ Disjoint (track T s) (track T d) := fun hv => h (.inl hv)
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hx
  constructor
  · rintro (hv|hv)
    · exact disjoint_left.mp hv hi hi
    exact hv (.inl rfl)
  rintro (hv|hv)
  · exact disjoint_left.mp hv hj hj
  exact hv (.inl rfl)

namespace guarded

variable (g : guarded δ T V a f)
include g

theorem clash {i j : ↥V ⊕ κ} (hi : openHop δ T (𝓛 i)) (hj : moves (𝓛 j))
    (hs : (𝓛 i).leg s) (hs' : (𝓛 j).leg s) : i = j := by
  obtain ⟨x,y,hx,_,hv⟩ := hi
  obtain ⟨r,t,hr⟩ := hj
  rw [hx] at hs
  rw [hr] at hs'
  change s = x ∨ s = y at hs
  change s = r ∨ s = t at hs'
  by_contra hn
  have h₁ := g _ _ _ _ _ _ hx hr (.inl hn)
  have h₂ := g _ _ _ _ _ _ hr hx (.inl (Ne.symm hn))
  rcases hs with rfl|rfl <;> rcases hs' with rfl|rfl
  · exact hv h₂
  · exact (links_both hv).1 h₁
  · exact (links_both hv).2 h₂
  exact hv h₁

theorem providers (he : DistinctEnds a f) (hn : ∀ z ∈ V, openHop δ T z)
    (hw : ∀ i s, (𝓛 i).leg s → s ∈ G) : Providers G V a f := by
  have h₁ (i : ↥V) : openHop δ T (𝓛 (.inl i)) := hn _ i.property
  have h₂ : ∀ i, moves (𝓛 i) := by
    rintro (i|i)
    · obtain ⟨x,y,hx,_⟩ := h₁ i
      exact ⟨x,y,hx⟩
    exact ⟨_,_,rfl⟩
  refine ⟨fun z hz => h₂ (.inl ⟨z,hz⟩),?_,hw,?_⟩
  · rintro (i|i) x y h
    · obtain ⟨s,d,hx,hv,_⟩ := h₁ i
      obtain ⟨rfl,rfl⟩ := Placed.move.inj (h.symm.trans hx)
      exact hv
    obtain ⟨rfl,rfl⟩ := Placed.move.inj h
    exact he.cross i i
  rintro (i|i) j s h h'
  · exact g.clash (h₁ i) (h₂ j) h h'
  rcases j with j|j
  · exact (g.clash (h₁ j) (h₂ _) h' h).symm
  change s = a i ∨ s = f i at h
  change s = a j ∨ s = f j at h'
  apply congrArg Sum.inr
  rcases h with h|h <;> rcases h' with h'|h'
  · exact he.up (h.symm.trans h')
  · exact (he.cross i j (h.symm.trans h')).elim
  · exact (he.cross j i (h'.symm.trans h)).elim
  exact he.down (h.symm.trans h')

end guarded

end Pulse
end AH.Census.Group
