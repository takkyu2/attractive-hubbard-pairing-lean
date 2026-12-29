module

public import Pairing.StreamPins
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering the orientation of a moving interval from an occupation difference -/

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
local notation "ℛ" => finePins I T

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

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

def uncolored (I : Type) [Fintype I] (T : Record X (side n)) (s : Strip X I (side n)) :=
  ∃ p q, s.BoundedBy (finePins I T) p q

def gradient (F : Node X I (side n) → ℝ) (s : Strip X I (side n)) :=
  F s.right - F s.left

theorem uncolored.copy (h : uncolored I T₀ s) (g : sameClock T₀ T) :
    uncolored I T s := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨p',ha⟩ := (g.pin I s.lo s.site).mp ⟨p,hp.first⟩
  obtain ⟨q',hb⟩ := (g.pin I s.hi s.site).mp ⟨q,hp.last⟩
  refine ⟨p',q',ha,hb,?_⟩
  intro v hv hv' b hc
  obtain ⟨b',hd⟩ := (g.pin I v s.site).mpr ⟨b,hc⟩
  exact hp.middle v hv hv' b' hd

namespace pinned

variable (g : pinned I T F₀)
include g

theorem difference (h : s.BoundedBy ℛ p q) :
    gradient F₀ s = bit q - bit p :=
  congrArg₂ (· - ·) (g _ _ _ h.last).symm (g _ _ _ h.first).symm

theorem rise (ht : uncolored I T s) (h : gradient F₀ s = 1) :
    s.BoundedBy ℛ false true := by
  obtain ⟨p,q,hp⟩ := ht
  rw [g.difference hp] at h
  cases p <;> cases q <;> norm_num [bit] at h
  exact hp

theorem fall (ht : uncolored I T s) (h : gradient F₀ s = -1) :
    s.BoundedBy ℛ true false := by
  obtain ⟨p,q,hp⟩ := ht
  rw [g.difference hp] at h
  cases p <;> cases q <;> norm_num [bit] at h
  exact hp

theorem rest (ht : uncolored I T s) (h : gradient F₀ s = 0) :
    ∃ p, s.BoundedBy ℛ p p := by
  obtain ⟨p,q,hp⟩ := ht
  rw [g.difference hp,sub_eq_zero] at h
  obtain rfl := field_bit_eq h
  exact ⟨_,hp⟩

end pinned

end Pulse
end AH.Census.Group
