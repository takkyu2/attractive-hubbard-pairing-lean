module

public import Pairing.BlankBand
public import Pairing.VisitSurvey
public import Pairing.WipeCalm

/-! # Closed-record survey after removing a union of complete bin footprints -/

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
local notation "α₁" => scanDial j S T t β h
local notation "Ω" => timing α₁ A δ x w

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

variable {Ω₀ : Type} {π : X → Ω₀} {ρ : Ω₀ → Ω₀ → ℕ} {o₀ : Ω₀}
  {r₀ r₁ r₂ r₃ K₀ : ℕ} {home : ι → Ω₀}

variable [Fintype ι] [Fintype J]
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {M M' : GibbsTrace.SqR (Node X I (side n))}

variable {T₄ : Record X (side n)}
local notation "𝖾" => (Surveyed j δ T₀ S A π ρ home r₁ N K L R t U β ν η E x w)
local notation "𝖿" => (Viewing j δ (blankRecord T) (traceBits I T₄) S A π ρ home r₁ N K L R t U β ν η E x w)

omit [Nonempty J] in
theorem Surveyed.calmer (ha : 𝖾) (hc : sameClock T₀ T) (hd : Calmer I T₀ T₄ A) : 𝖿 := by
  obtain ⟨_,F,c,o,h,r,K',r₂,D,hs,hp,hx,hy,hh,hk⟩ := ha
  apply Viewing.blank (T₀ := T₀) _ hc
  refine ⟨_,F,c,o,h,r,K',D,moving F c A (projected j S T₀),hs,hp,hx,hy,?_,?_⟩
  · intro b hb k h
    have he : stays F c (A b) (projected j S T₀) :=
      of_not_not fun hn => hb (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact hd b _ (stays_same_at (hs.band.fill.1.sub b) he pinned_trace h)
  exact (Nat.add_le_add hp.clean.read.count (Nat.mul_le_mul_right N hh)).trans
    ((Nat.le_add_right ..).trans hk)

end Passage
end AH.Census.Group.Heat.Motion
