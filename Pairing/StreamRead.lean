module

public import Pairing.StreamOpen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An ordinary hop is determined by two bit changes and their nonzero common line -/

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
local notation "𝓛" => live V a f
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

namespace Assembly
variable (g : Assembly T G V a f)
include g

theorem source (hm : s ∈ G) (hs : s.BoundedBy ℛ false true) :
    ∃ i d, 𝓛 i = .move s d := by
  rcases g.total s hm with ⟨p,hp⟩|⟨i,hi⟩
  · obtain ⟨_,ha,hb⟩ := hs.collision (i := 0) (j := 0) hp rfl
    exact (Bool.false_ne_true (ha.trans hb.symm)).elim
  obtain ⟨x,y,hx⟩ := g.motion i
  have hh := g.valid i
  rw [hx] at hh hi
  change s = x ∨ s = y at hi
  rcases hi with rfl|rfl
  · exact ⟨i,_,hx⟩
  exact (Bool.false_ne_true (hs.collision (i := 0) (j := 0) hh.2.1 rfl).2.1).elim

theorem sink (hm : d ∈ G) (hs : d.BoundedBy ℛ true false) :
    ∃ i s, 𝓛 i = .move s d := by
  rcases g.total d hm with ⟨p,hp⟩|⟨i,hi⟩
  · obtain ⟨_,ha,hb⟩ := hs.collision (i := 0) (j := 0) hp rfl
    exact (Bool.false_ne_true (hb.trans ha.symm)).elim
  obtain ⟨x,y,hx⟩ := g.motion i
  have hh := g.valid i
  rw [hx] at hh hi
  change d = x ∨ d = y at hi
  rcases hi with rfl|rfl
  · exact (Bool.false_ne_true (hs.collision (i := 0) (j := 0) hh.1 rfl).2.2).elim
  exact ⟨i,_,hx⟩

theorem read (hg : 𝓙₁) (hs : s ∈ G) (hd : d ∈ G)
    (hp : s.BoundedBy ℛ false true) (hq : d.BoundedBy ℛ true false)
    (h : ¬ unlinkable δ T s d) : Placed.move s d ∈ V := by
  obtain ⟨i,x,hx⟩ := g.source hs hp
  obtain ⟨j,y,hy⟩ := g.sink hd hq
  have he : i = j := of_not_not fun hn => h (hg _ _ _ _ _ _ hx hy (.inl hn))
  subst j
  have he' : x = d := (Placed.move.inj (hx.symm.trans hy)).2
  subst x
  rcases i with i|i
  · exact hx ▸ (show 𝓛 (.inl i) ∈ V from i.property)
  exact (h (hg _ _ _ _ _ _ hx hy (.inr ⟨i,rfl⟩))).elim

theorem identify (hg : 𝓙₁) (h₁ : openHop δ T z) (h₂ : ∀ s, z.leg s → s ∈ G) :
    z ∈ V ↔ z.valid ℛ := by
  refine ⟨fun hz => g.valid (.inl ⟨z,hz⟩),?_⟩
  obtain ⟨s,d,rfl,_,h⟩ := h₁
  intro he
  exact g.read hg (h₂ _ (.inl rfl)) (h₂ _ (.inr rfl)) he.1 he.2.1 h

end Assembly

end Pulse
end AH.Census.Group
