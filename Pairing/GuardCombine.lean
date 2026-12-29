module

public import Pairing.GuardPlanes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combining oriented isolation of the background with two-sided separation of new moves -/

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
local notation "𝐏" => finePins I T₀
local notation "𝐐" => atPin 𝐏 (pinSlot X I u₀) x₀ q

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

variable {field : B → X → ℝ} {loc : ι → B → X} {K : ℕ}

variable {Z₁ : Finset ι} {W : X → Prop} {words : ι → Word B I} {H₀ : Finset B}

variable {K' R : ℕ} {E D₀ ν : ℝ}

variable {q₀ q₁ : Block X I n} {s₀ s₁ : Strip X I (side n)}
  {base : Finset (Block X I n)} {v₁ : Word B I}

local notation "𝐇" => Across δ T₀ V V'
local notation "𝐐₀" => Alone δ T₀ V

variable {v₂ : Fin (side n)} {u₂ : Node X I (side n)}

variable {ports : Socket ι Ξ (Strip X I (side n))} {links : Socket ι Ξ (Node X I (side n))}
    {κ : Type} {up down : κ → Strip X I (side n)}

variable {u₃ : Node X I (side n)}

variable {G₀ : Finset (Strip X I (side n))}
local notation "𝐔" => joinMoves base parts Z₀
local notation "𝐓" => Pulse.trim G₀ 𝐔
local notation "𝐑" => Pulse.trim G₀ base

def CrossFree (δ : I → X) (T : Record X (side n)) (V : Finset (Block X I n)) :=
  ∀ q ∈ V, ∀ q' ∈ V, q ≠ q' → unlinkable δ T q.upper q'.lower

def Avoids (δ : I → X) (T : Record X (side n))
    (V : Finset (Block X I n)) (up down : κ → Strip X I (side n)) :=
  ∀ q ∈ V, ∀ k, unlinkable δ T q.upper (down k) ∧ unlinkable δ T (up k) q.lower

theorem Alone.cross (h : 𝐐₀) : CrossFree δ T₀ V :=
  fun q hq u hu hn => h _ hq _ hu hn _ _ q.leg_upper u.leg_lower

theorem Across.left (h : 𝐇) (hq : q₀ ∈ V) (hr : q₁ ∈ V') :
    unlinkable δ T₀ q₀.upper q₁.lower :=
  h _ hq _ hr _ _ q₀.leg_upper q₁.leg_lower

theorem isolated_join (h : CrossFree δ T₀ 𝐑)
    (ha : ∀ i ∈ Z₀, Alone δ T₀ (parts i))
    (hp : ∀ i ∈ Z₀, ∀ j ∈ Z₀, i ≠ j → Across δ T₀ (parts i) (parts j))
    (hb : ∀ i ∈ Z₀, Across δ T₀ (parts i) base) :
    CrossFree δ T₀ 𝐓 := by
  intro q hq u hu hn
  obtain ⟨hq,hq'⟩ := trim_mem.mp hq
  obtain ⟨hu,hu'⟩ := trim_mem.mp hu
  rcases mem_union.mp hq with hq|hq <;> rcases mem_union.mp hu with hu|hu
  · exact h _ (trim_mem.mpr ⟨hq,hq'⟩) _ (trim_mem.mpr ⟨hu,hu'⟩) hn
  · obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
    exact (hb i hi).flip.left hq hu
  · obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hq
    exact (hb i hi).left hq hu
  obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hq
  obtain ⟨j,hj,hu⟩ := mem_biUnion.mp hu
  by_cases he : i = j
  · subst j
    exact (ha i hi).cross _ hq _ hu hn
  exact (hp i hi j hj he).left hq hu

theorem avoids_join (h : Avoids δ T₀ 𝐑 up down)
    (ha : ∀ i ∈ Z₀, ∀ k, FarFrom T₀ (parts i) (up k) ∧ FarFrom T₀ (parts i) (down k)) :
    Avoids δ T₀ 𝐓 up down := by
  intro q hq k
  obtain ⟨hq,hq'⟩ := trim_mem.mp hq
  rcases mem_union.mp hq with hq|hq
  · exact h _ (trim_mem.mpr ⟨hq,hq'⟩) k
  obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hq
  obtain ⟨hu,hd⟩ := ha i hi k
  exact ⟨.inl (hd _ hq _ q.leg_upper),.inl (hu _ hq _ q.leg_lower).symm⟩

theorem guarded_of (h : CrossFree δ T₀ V) (ha : Avoids δ T₀ V up down)
    (hp : ∀ i j, unlinkable δ T₀ (up i) (down j)) :
    guarded δ T₀ V up down := by
  rintro (i|i) (j|j) s d s' d' hq hu hn
  · have he : i.val ≠ j.val := by
      rintro e
      have eq := Subtype.ext e
      rcases hn with hn|⟨k,hk⟩
      · exact hn (congrArg Sum.inl eq)
      contradiction
    have ht := h _ i.property _ j.property he
    change i.val = _ at hq
    change j.val = _ at hu
    rw [hq,hu] at ht
    exact ht
  · have ht := (ha _ i.property j).1
    change i.val = _ at hq
    rw [hq,(Placed.move.inj hu).2] at ht
    exact ht
  · have ht := (ha _ j.property i).2
    change j.val = _ at hu
    rw [hu,(Placed.move.inj hq).1] at ht
    exact ht
  rw [← (Placed.move.inj hq).1,← (Placed.move.inj hu).2]
  exact hp i j

end Passage
end AH.Census.Group.Heat.Motion
