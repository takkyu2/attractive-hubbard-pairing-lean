module

public import Pairing.NameInject
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The time support of either leg of an ordinary move is confined to its bin -/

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

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝔹" => copy a A δ T₀ S t β x w z V

def Contained (T : Record X (side n)) (b : Bin n) (q : Block X I n) :=
  ∀ s, q.leg s → ∀ u ∈ Sweep.Panel.track T s, Wire.zIndex n u ∈ b.indices

omit [Nonempty J] in
theorem contained (hp : Pulse.Jump j S T₀ b'₀ c' d'₀ h i' q₀) (hs : b'₀.indices ⊆ S) :
    Contained T₀ b'₀ q₀ := by
  obtain ⟨_,_,_,_,hb,hw,_,_,rfl⟩ := hp
  intro s hleg u hu
  rcases hleg with rfl|rfl
  · exact hw.a.admitted I hb hs hu
  exact hw.d.admitted I hb hs hu

structure Departure (T : Record X (side n)) (A : B → Bin n) (δ : I → X)
    (x : X) (w : Word B I) (b : B) (q : Block X I n) : Prop where
  step : w b ≠ none
  began : begins (A b) q
  inside : Contained T (A b) q
  common : Common I T q
  hop : nextTo δ q.upper.site q.lower.site
  pre : q.lower.site = beforeBin A δ x w b
  post : q.upper.site = beforeBin A δ x w b + direction δ (w b)

structure Spread (T : Record X (side n)) (A : B → Bin n) (δ : I → X)
    (x : X) (w : Word B I) (V : Finset (Block X I n)) : Prop where
  covers : ∀ q ∈ V, ∃ b, Departure T A δ x w b q
  single : ∀ q ∈ V, ∀ q' ∈ V, ∀ b, begins (A b) q → begins (A b) q' → q = q'

theorem copy.spread (hc : 𝔹) : Spread T₀ A δ x w V := by
  obtain ⟨_,hd,ht,hw,g,hg,rfl⟩ := hc
  constructor
  · intro q hq
    obtain ⟨l,_,rfl⟩ := mem_image.mp hq
    have hh := (hg l).same (hd.sub _) ht
    refine ⟨l.val,l.property,hh.start,contained hh (hd.sub _),hh.common (hd.sub _),
      ?_,hg.pre hw l,hg.post hw l⟩
    have he : (g l).lower.site = _ := hh.sites.1
    have hf : (g l).upper.site = _ := hh.sites.2
    rw [he,hf]
    exact adjacent_hop (T := a.T) (S := S) (h := a.h) (t := t) (β := β) hw l
  have identify (l : Steps w) (b : B) (hb : begins (A b) (g l)) : l.val = b := by
    obtain ⟨u,hu,hu'⟩ := (hg l).start
    obtain ⟨v,hv,hv'⟩ := hb
    obtain rfl := (pins_strict X I).injective (hu.symm.trans hv)
    exact of_not_not fun h => disjoint_left.mp (hd.dis _ _ h) hu' hv'
  intro q hq q' hq' b hb hb'
  obtain ⟨l,_,rfl⟩ := mem_image.mp hq
  obtain ⟨l',_,rfl⟩ := mem_image.mp hq'
  exact congrArg g (Subtype.ext ((identify l b hb).trans (identify l' b hb').symm))

end Passage
end AH.Census.Group.Heat.Motion
