module

public import Pairing.StreamNet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical consistency is equivalent to the balance at each interval -/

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
local notation "ψ" => paint I T₀ F₀
local notation "𝓦₀" => physical I T₀ F₀

variable {s₀ d₀' : Strip X I (side n)}

local notation "𝓔" => balance V a f
local notation "𝓔₀" => Providers G V a f

omit [AddCommGroup X] in
theorem Providers.motion (g : 𝓔₀) (i : ↥V ⊕ κ) : moves (𝓛 i) := by
  rcases i with i|i
  · exact g.moving _ i.property
  exact ⟨_,_,rfl⟩

namespace Assembly
variable (g : Assembly T G V a f)
include g

theorem providers : 𝓔₀ := by
  refine ⟨g.moving,?_,g.within,g.single⟩
  rintro i s d hi rfl
  have hh := g.valid i
  rw [hi] at hh
  exact Bool.false_ne_true (hh.1.collision (i := 0) (j := 0) hh.2.1 rfl).2.1

theorem colors (hs : s ∈ G) : uncolored I T s := by
  rcases g.total _ hs with ⟨p,hp⟩|⟨i,hi⟩
  · exact ⟨p,p,hp⟩
  obtain ⟨x,y,hx⟩ := g.motion i
  have hh := g.valid i
  rw [hx] at hi hh
  change s = x ∨ s = y at hi
  rcases hi with rfl|rfl
  · exact ⟨_,_,hh.1⟩
  exact ⟨_,_,hh.2.1⟩

variable [Fintype κ]

theorem conservation (hp : pinned I T F₀) (hs : s ∈ G) :
    gradient F₀ s = 𝓔 s := by
  by_cases hv : ∃ i, (𝓛 i).leg s
  · obtain ⟨i,hi⟩ := hv
    obtain ⟨x,y,hx⟩ := g.motion i
    have hh := g.valid i
    obtain ⟨hl,hr⟩ := g.providers.pair hx
    rw [hx] at hi hh
    change s = x ∨ s = y at hi
    rcases hi with rfl|rfl
    · rw [hp.difference hh.1,hl]; norm_num [bit]
    rw [hp.difference hh.2.1,hr]; norm_num [bit]
  obtain ⟨p,hs'⟩ := (g.total _ hs).resolve_right hv
  rw [no_provider hv,hp.difference hs',sub_self]

end Assembly

variable [Fintype κ]

theorem Providers.assemble (g : 𝓔₀) (hc : ∀ s ∈ G, uncolored I T s)
    (hp : pinned I T F₀) (hd : ∀ s ∈ G, gradient F₀ s = 𝓔 s) :
    Assembly T G V a f := by
  refine ⟨g.moving,?_,g.within,?_,g.single⟩
  · intro i
    obtain ⟨s,d,he⟩ := g.motion i
    have hs := g.within i s (by rw [he]; exact .inl rfl)
    have hh := g.within i d (by rw [he]; exact .inr rfl)
    obtain ⟨h₁,h₂⟩ := g.pair he
    have hl := hp.rise (hc _ hs) ((hd _ hs).trans h₁)
    have hr := hp.fall (hc _ hh) ((hd _ hh).trans h₂)
    rw [he]
    exact ⟨hl,hr,hl.apart hr⟩
  intro s hs
  by_cases hv : ∃ i, (𝓛 i).leg s
  · exact .inr hv
  exact .inl (hp.rest (hc _ hs) ((hd _ hs).trans (no_provider hv)))

theorem Providers.produce (g : 𝓔₀) (hc : ∀ s ∈ G, uncolored I T₀ s)
    (hp : 𝓦₀) (hd : ∀ s ∈ G, gradient F₀ s = 𝓔 s) :
    Assembly ψ G V a f :=
  g.assemble (fun s h => (hc s h).copy paint_clock) (paint_pins hp) hd

end Pulse
end AH.Census.Group
