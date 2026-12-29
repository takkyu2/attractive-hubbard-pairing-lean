module

public import Pairing.GuardFixed
public import Pairing.BlankRoad

/-! # The fixed inventory and its guards only use the unlabelled clock -/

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

variable {v₂ : Fin (side n)} {u₂ : Node X I (side n)}

variable {ports : Socket ι Ξ (Strip X I (side n))} {links : Socket ι Ξ (Node X I (side n))}
    {κ : Type} {up down : κ → Strip X I (side n)}

variable {u₃ : Node X I (side n)}

variable {G₀ : Finset (Strip X I (side n))}

open Wick.Clock.ArrayCore
variable {r₀ : ι ≃ Ξ} {cut₀ : ι → Option Bool}

variable (hc : sameClock T₀ T)
include hc

theorem Fixed.transport (hf : Fixed δ T₀ t U μ β G₀ base ports L) :
    Fixed δ T t U μ β G₀ base ports L where
  gaps _ hs := (hf.gaps _ hs).copy hc
  size s hs := by rw [← hc.same_track]; exact hf.size s hs
  includes := hf.includes
  complete := hf.complete
  known q hq := by
    obtain ⟨g,h⟩ := hf.known q hq
    exact ⟨⟨g.upper.copy hc,g.lower.copy hc,g.up,g.down⟩,h⟩
  rate := by simpa only [ratesIn,hc.same_lines] using hf.rate
  separate _ hq _ hr hn := shift_unlinkable hc (hf.separate _ hq _ hr hn)
  entry _ hq i := shift_unlinkable hc (hf.entry _ hq i)
  exit _ hq j := shift_unlinkable hc (hf.exit _ hq j)
  opens _ hq b := ⟨shift_unlinkable hc (hf.opens _ hq b).1,shift_unlinkable hc (hf.opens _ hq b).2⟩

theorem Strips.transport (hs : Strips T₀ A A' S S' L τ₀ τ₁ τ₂ α γ p ports) :
    Strips T A A' S S' L τ₀ τ₁ τ₂ α γ p ports := by
  have h (s : Strip X I (side n)) (u : Node X I (side n)) (w : Pulse.shows I T₀ s u) :
      Pulse.shows I T s u := ⟨w.1.copy hc,w.2⟩
  exact ⟨hs.front,hs.rear,hs.early,hs.late,hs.bins,hs.bins',
    fun x hx => ⟨Observed.transport hc (hs.reads x hx).1,Observed.transport hc (hs.reads x hx).2⟩,
    ⟨fun _ => h _ _ (hs.shows.early _),fun _ => h _ _ (hs.shows.late _),
     fun _ => h _ _ (hs.shows.gain _),fun _ => h _ _ (hs.shows.loss _)⟩,hs.x,hs.y⟩

omit [Fintype B] in
theorem cover_transport (h : Covers T₀ φ τ A) : Covers T φ τ A := by
  intro b u x q ha hb hp
  obtain ⟨q',hp'⟩ := (hc.pin I _ _).mpr ⟨q,hp⟩
  exact h b u x q' ha hb hp'

theorem Surroundings.transport (hs : Surroundings δ T₀ A A' τ τ' φ base) :
    Surroundings δ T A A' τ τ' φ base where
  bits u x p hp := by
    obtain ⟨q,hq⟩ := (hc.pin I _ _).mpr ⟨p,hp⟩
    exact hs.bits u x q hq
  first := cover_transport hc hs.first
  last := cover_transport hc hs.last
  clear := by simpa only [Screen, Touches, hc.same_track] using hs.clear
  clear' := by simpa only [Screen, Touches, hc.same_track] using hs.clear'
  end₁ := hs.end₁
  end₂ := hs.end₂

end Passage
end AH.Census.Group.Heat.Motion
