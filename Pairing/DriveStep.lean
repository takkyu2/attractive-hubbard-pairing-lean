module

public import Pairing.DriveTurn
public import Pairing.MosaicWord
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sign of one actual hopping tile and displacement of a recorded word -/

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

variable {i₀ : I}

omit [Fintype I] [Fintype X] in
theorem turn_dir (hs : Simple δ) (x : X) (v : Option (Dir I)) (i : I) :
    Beacon.flow δ i (x + direction δ v) x = (Heat.hop v i : ℝ) := by
  rcases v with _|⟨j,_|_⟩
  · simpa [direction,Heat.hop] using Beacon.flow_self hs i x
  · simpa [direction,offset,Heat.hop,src,dst,Strong.direction] using
      Beacon.flow_arc hs i ((x,j),true)
  by_cases h : j = i <;>
    simpa [direction,offset,Heat.hop,src,dst,Strong.direction,h] using
      Beacon.flow_arc hs i ((x + -δ j,j),false)

theorem turn_sites (hs : Simple δ) (v : Block X I n) (i : I) :
    Beacon.stride δ i v = Beacon.flow δ i v.upper.site v.lower.site := by
  cases v with
  | quiet => exact (Beacon.flow_self hs _ _).symm
  | move => rfl

theorem copy.displacement (hc : 𝓒) (hs : Simple δ) (i : I) :
    (∑ v ∈ V, Beacon.stride δ i v) = (Heat.rise w i : ℝ) := by
  obtain ⟨_,hd,_,hw,g,hg,rfl⟩ := hc
  have hi := Pulse.Family.inj hg hd Subtype.val_injective
  rw [sum_image hi.injOn,Heat.rise,Int.cast_sum]
  calc
    _ = ∑ l : Steps w, (Heat.hop (w l.val) i : ℝ) := by
      refine sum_congr rfl fun l _ => ?_
      rw [turn_sites hs,hg.pre hw l,hg.post hw l,turn_dir hs]
    _ = _ := by
      rw [sum_over (fun b => w b ≠ none) (fun b => (Heat.hop (w b) i : ℝ))]
      refine sum_congr rfl fun b _ => ?_
      by_cases he : w b = none
      · simp [he,Heat.hop,direction]
      rw [ite_eq_left he]

def netChange (v : Route X I A A') (i : I) :=
  Heat.rise v.1.2.2.1 i + Heat.rise v.1.2.2.2 i

theorem written.displacement (hc : written a a' A A' δ T' S S' t β x v V)
    (hs : Simple δ) (hd : Disjoint S S') (i : I) :
    (∑ q ∈ V, Beacon.stride δ i q) = (netChange v i : ℝ) := by
  obtain ⟨_,_,h,h',rfl⟩ := hc
  rw [sum_union (h.inside.disjoint h'.inside hd),h.displacement hs,h'.displacement hs,
    netChange,Int.cast_add]

end Passage
end AH.Census.Group.Heat.Motion
