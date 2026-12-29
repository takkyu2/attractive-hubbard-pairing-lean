module

public import Pairing.ClockBoundary
public import Pairing.PhotoMarks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First observed bit in each bin using the clock retained by an edit -/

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
local notation "R₀" => Ribbon S A L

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
local notation "𝓞" => overlay F₀ layer Z₀
local notation "𝚻" => paint I T₀ 𝓞
local notation "𝖯" => Prepared j δ F c₀ S A T₀ K L h t U β η
local notation "𝖤" => Photo.initial j F c₀ S A 𝚻 field loc Z₀

def Samples (T : Record X (side n)) (A : B → Bin n) (φ : Node X I (side n) → ℝ)
    (f : B → X → ℝ) :=
  ∀ b i x q, i < (A b).len → T ((A b).stage i) = some (x,q) → Lead T (A b) x i →
    φ (pinSlot X I ((A b).stage i),x) = f b x

def Starts (T : Record X (side n)) (A : B → Bin n)
    (layer : ι → Node X I (side n) → ℝ) (loc : ι → B → X) (Z : Finset ι) :=
  ∀ l ∈ Z, Samples T A (layer l) (fun b => Wire.pin (loc l b))

omit [Fintype B] [Fintype X] [AddCommGroup X] [Nonempty J] in
theorem first_read (hr : (A b).indices ⊆ S) (hl : 2*L ≤ (A b).len)
    (hf : frequent F c₀ (A b) (projected j S T₀) L) (hc : F c' = c₀) :
    ∃ i q, i < (A b).len ∧ T₀ ((A b).stage i) = some (j c',q) ∧ Lead T₀ (A b) (j c') i := by
  let W := (range (A b).len).filter fun i => ∃ q, T₀ ((A b).stage i) = some (j c',q)
  obtain ⟨i,q,_,_,hi⟩ := hf _ hc 0 (by simpa)
  have hW : W.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi.1,q,(projected_mark hr hi.1).mp hi⟩⟩
  obtain ⟨h,p,hp⟩ := mem_filter.mp (min'_mem W hW)
  exact ⟨_,p,mem_range.mp h,hp,fun k q hk hq =>
    min'_le W k (mem_filter.mpr ⟨mem_range.mpr hk,q,hq⟩)⟩

omit [Nonempty J] in
theorem sampled (h₀ : 𝖯) (r : R₀) (hφ : Pulse.physical I T₀ 𝓞)
    (hg : Samples T₀ A F₀ field) (hw : Starts T₀ A layer loc Z₀) :
    𝖤 := by
  intro b c hc
  obtain ⟨i,q,hi,hq,hs⟩ := first_read (r.fill.1.sub b) (r.long b) (h₀.clean.read.pins b) hc
  obtain ⟨p,hp⟩ := (paint_clock (F₀ := 𝓞) (I := I) _ _).mp ⟨q,hq⟩
  refine ⟨i,p,(projected_mark (r.fill.1.sub b) hi).mpr hp,?_⟩
  rw [paint_pins hφ _ _ _ ((fine_some I _).mpr ⟨_,rfl,hp⟩),overlay,Field.load,hg _ _ _ _ hi hq hs]
  exact congrArg (_ + ·) (sum_congr rfl fun l hl => hw l hl b i _ q hi hq hs)

end Passage
end AH.Census.Group.Heat.Motion
