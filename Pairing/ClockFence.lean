module

public import Pairing.ClockClear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A move is bracketed by observations on both sites in its own bin -/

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
local notation "B₀" => beforeBin A δ x w

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}
local notation "𝓐" => Pulse.Jump j S T b'₀ c' d'₀ h i' v₀

def Lead (T : Record X (side n)) (b : Bin n) (x : X) (i : ℕ) :=
  ∀ l q, l < b.len → T (b.stage l) = some (x,q) → i ≤ l

def Tail (T : Record X (side n)) (b : Bin n) (x : X) (i : ℕ) :=
  ∀ l q, l < b.len → T (b.stage l) = some (x,q) → l ≤ i

omit [Nonempty J] in
theorem bracket (h₁ : 𝓐) (hs : b'₀.indices ⊆ S)
    (hx : x₀ = v₀.lower.site ∨ x₀ = v₀.upper.site) :
    (Lead T b'₀ x₀ i → i ≤ i') ∧ (Tail T b'₀ x₀ i → i' < i) := by
  obtain ⟨l,r,l',r',_,hw,he,hl,rfl⟩ := h₁
  obtain ⟨p,hp⟩ := hw.a.left
  obtain ⟨q,hq⟩ := hw.a.right
  obtain ⟨p',hp'⟩ := hw.d.left
  obtain ⟨q',hq'⟩ := hw.d.right
  change x₀ = j d'₀ ∨ x₀ = j c' at hx
  rcases hx with rfl|rfl
  · have hdl := hw.d.lt.trans hw.d.bound
    exact ⟨fun f => le_trans (f l' p' hdl ((projected_mark hs hdl).mp hp')) (by omega),
      fun f => lt_of_lt_of_le (by omega : i' < r')
        (f r' q' hw.d.bound ((projected_mark hs hw.d.bound).mp hq'))⟩
  have hal := hw.a.lt.trans hw.a.bound
  exact ⟨fun f => le_trans (f l p hal ((projected_mark hs hal).mp hp)) (by omega),
    fun f => lt_of_lt_of_le (by omega : i' < r)
      (f r q hw.a.bound ((projected_mark hs hw.a.bound).mp hq))⟩

theorem copy.bracket (hc : 𝓒) (hb : w b ≠ none)
    (hx : x₀ = B₀ b ∨ x₀ = B₀ b + direction δ (w b)) :
    (Lead T' (A b) x₀ i → i ≤ ↑(z ⟨b,hb⟩)) ∧
    (Tail T' (A b) x₀ i → ↑(z ⟨b,hb⟩) < i) := by
  obtain ⟨_,hd,ht,hw,g,hg,_⟩ := hc
  let l : Steps w := ⟨b,hb⟩
  have hx' : x₀ = (g l).lower.site ∨ x₀ = (g l).upper.site := by
    rw [hg.pre hw l,hg.post hw l]; exact hx
  exact Passage.bracket ((hg l).same (hd.sub _) ht) (hd.sub _) hx'

end Passage
end AH.Census.Group.Heat.Motion
