module

public import Pairing.PulseDress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Writing the physical pin bits of an occupation field on a fixed clock -/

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
local notation "Λ" => lines δ t U μ β T

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}
local notation "Λ₂" => lines δ t U μ β T'

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)}
local notation "𝓦" => wages M

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

def pinned (I : Type) [Fintype I] (T : Record X (side n)) (F : Node X I (side n) → ℝ) :=
  ∀ u x p, atPin (finePins I T) u x p → bit p = F (u,x)

def physical (I : Type) [Fintype I] (T : Record X (side n)) (F : Node X I (side n) → ℝ) :=
  ∀ u x p, atPin (finePins I T) u x p → F (u,x) = 0 ∨ F (u,x) = 1

def paint (I : Type) [Fintype I] (T : Record X (side n)) (F : Node X I (side n) → ℝ) :
    Record X (side n) :=
  fun v => (T v).map fun t => (t.1,decide (F (pinSlot X I v,t.1) = 1))

def traceBits (I : Type) [Fintype I] (T : Record X (side n)) (w : Node X I (side n)) : ℝ :=
  if atPin (finePins I T) w.1 w.2 true then 1 else 0

local notation "ψ" => paint I T₀ F₀
local notation "𝓦₀" => physical I T₀ F₀
local notation "𝓜₀" => pinned I T F₀

theorem pinned_trace : pinned I T (traceBits I T) := by
  intro u x p hp
  cases p <;> simp [bit,traceBits,atPin,show finePins I T u = some _ from hp]

theorem pinned.physical (g : pinned I T F₀) : physical I T F₀ := by
  intro u x p hp
  rw [← g u x p hp]
  cases p <;> simp [bit]

theorem paint_clock : sameClock T₀ ψ := by
  intro v x
  cases h : T₀ v with
  | none => simp [paint,h]
  | some z => obtain ⟨y,b⟩ := z; simp [paint,h]

theorem field_bit_eq (h : bit p = bit q) : p = q := by
  cases p <;> cases q <;> simp_all [bit]

theorem paint_pins (h : 𝓦₀) : pinned I ψ F₀ := by
  intro u x p hp
  obtain ⟨i,rfl,hi⟩ := (fine_some I _).mp hp
  obtain ⟨q,hq⟩ := (paint_clock i x).mpr ⟨p,hi⟩
  have hv := h _ _ q ((fine_some I _).mpr ⟨i,rfl,hq⟩)
  simp only [paint,hq,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and] at hi
  rcases hv with hv|hv <;> simp [← hi,hv,bit]

theorem unique_record (g : sameClock T₀ T) (h : 𝓜₀) : ψ = T := by
  funext i
  cases he : T i with
  | none =>
    have hi := (g.empty i).mpr he
    simp [paint,hi]
  | some z =>
    obtain ⟨x,p⟩ := z
    obtain ⟨q,hq⟩ := (g i x).mpr ⟨p,he⟩
    have hv := h _ _ p ((fine_some I _).mpr ⟨i,rfl,he⟩)
    cases p <;> simp [paint,hq,← hv,bit]

end Pulse
end AH.Census.Group
