module

public import Pairing.GuardRestore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Regularity of every chosen move on the retained clock -/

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

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

local notation "𝐗" => written a a' A A' δ T₀ S S' t β x v V
local notation "𝐘" => Follows S S' δ x v φ

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}
local notation "𝔹" => copy a A δ T₀ S t β x w z V

variable {v₂ : Fin (side n)} {u₂ : Node X I (side n)}

variable {ports : Socket ι Ξ (Strip X I (side n))} {links : Socket ι Ξ (Node X I (side n))}
    {κ : Type} {up down : κ → Strip X I (side n)}

variable {u₃ : Node X I (side n)}

variable {G₀ : Finset (Strip X I (side n))}

open Wick.Clock.ArrayCore
variable {r₀ : ι ≃ Ξ} {cut₀ : ι → Option Bool}
local notation "𝐘₀" => dilate t U

local notation "𝕣" => Prepared (Dial.e a) δ F c₀ S A T₀ K L (Dial.h a) t U β η
local notation "𝕤" => strand (Dial.e a) F c₀ A δ x w
local notation "𝕘" => GapScales (dt (side n)*(β*U/2)) 𝐘₀ L (Dial.h a)

theorem copy.rates (hc : 𝔹) (hd : Simple δ) (hp : 𝕣) (hw : 𝕤)
    (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β) (hη : 0 < η) (he : η ≤ 1/2)
    (hg : 𝕘) (hh : 12/𝐘₀^99 ≤ 1) : ratesIn δ T₀ t U μ β V := by
  obtain ⟨_,hl,hs,_,g,hg',rfl⟩ := hc
  intro q hq
  obtain ⟨l,_,rfl⟩ := mem_image.mp hq
  obtain ⟨j,hj,hc⟩ := (hw l).2
  have he' : F (invFun a.e (B₀ l.val + direction δ (w l.val))) = c₀ := by
    rw [← hj,leftInverse_invFun a.e.injective j,hc]
  have hn := adjacent_hop (T := T₀) (S := S) (h := a.h) (t := t) (β := β) hw l
  exact (((hg' l).same (hl.sub _) hs).regular (μ := μ) (hl.sub _) hd hn
    (hp.clean.read.pins _) he' ht hu hβ hg hp.loss hη he hh).1

theorem written.rates {G' : Type} {F' : J' → G'} {c'₀ : G'}
    (hc : 𝐗) (hd : Simple δ)
    (hp : Prepared a.e δ F c₀ S A T₀ K L a.h t U β η)
    (hp' : Prepared a'.e δ F' c'₀ S' A' T₀ K' L a'.h t U β η)
    (hw : strand a.e F c₀ A δ x v.1.2.2.1)
    (hw' : strand a'.e F' c'₀ A' δ v.1.2.1 v.1.2.2.2)
    (ht : 0 < t) (hu : 0 < U) (hβ : 0 < β) (hη : 0 < η) (he : η ≤ 1/2)
    (hg : 𝕘) (hg' : GapScales (dt (side n)*(β*U/2)) 𝐘₀ L a'.h)
    (hh : 12/𝐘₀^99 ≤ 1) : ratesIn δ T₀ t U μ β V := by
  obtain ⟨_,_,ha,hb,rfl⟩ := hc
  intro q hq
  rcases mem_union.mp hq with hq|hq
  · exact ha.rates hd hp hw ht hu hβ hη he hg hh q hq
  exact hb.rates hd hp' hw' ht hu hβ hη he hg' hh q hq

end Passage
end AH.Census.Group.Heat.Motion
