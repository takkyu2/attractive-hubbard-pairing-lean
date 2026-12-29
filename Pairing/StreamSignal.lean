module

public import Pairing.StreamBase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A unit occupation step has incidence one on the unique interval carrying its column -/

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
local notation "d₀" => Fintype.card I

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

variable {s₀ d₀' : Strip X I (side n)}

variable {layer : ι → Node X I (side n) → ℝ} {Z' : Finset ι}

open Fibre Fibre.Lane
variable {Ω : Type} {ℓ ℓ' : ι → Pick Ω} {g₀ : ι ≃ Ω} {y₀ : ι → Option Bool}
  {C₀ : Socket ι Ω (Strip X I (side n))} {D₀ : Socket ι Ω (Node X I (side n))}

variable {t₀ t₁ : Stamp (side n) (Sweep.width X I)}

def holdsAt (s : Strip X I (side n)) (u : Node X I (side n)) := ∃ j, s.pos j = u

def signal (u w : Node X I (side n)) : ℝ :=
  if u.1 ≤ w.1 then Wire.pin u.2 w.2 else 0

omit [AddCommGroup X] in
theorem holds_iff : holdsAt s w₀ ↔ s.site = w₀.2 ∧ s.lo < w₀.1 ∧ w₀.1 ≤ s.hi := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨rfl,s.loc i⟩
  rintro ⟨hx,hh⟩
  obtain ⟨i,hi⟩ := (s.pos_iff w₀.1).mpr hh
  exact ⟨i,Prod.ext hi hx⟩

theorem holdsAt.same (h : uncolored I T s) (h' : uncolored I T d)
    (he : holdsAt s w₀) (he' : holdsAt d w₀) : s = d := by
  obtain ⟨_,_,hh⟩ := h
  obtain ⟨_,_,hh'⟩ := h'
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := he'
  exact (hh.collision hh' (hi.trans hj.symm)).1

omit [AddCommGroup X] in
theorem signal_slope : gradient (signal w₀) s = if holdsAt s w₀ then 1 else 0 := by
  rw [gradient,holds_iff,Span.left,Span.right]
  simp only [signal,Wire.pin]
  by_cases hx : s.site = w₀.2
  · have hh := s.lt
    simp only [hx,true_and,ite_true]
    split_ifs <;> norm_num <;> omega
  simp [hx]

theorem holdsAt.derivative (h : uncolored I T s) (h' : uncolored I T d)
    (he : holdsAt d w₀) : gradient (signal w₀) s = unit s d := by
  rw [signal_slope,unit]
  have hh : holdsAt s w₀ ↔ s = d := ⟨fun hv => holdsAt.same h h' hv he,by rintro rfl; exact he⟩
  rw [hh]

def markTime (z : Block X I n) := max (z.lower.time 0) (z.upper.time 0)

def thrust (z : Block X I n) (w : Node X I (side n)) :=
  signal (markTime z,z.upper.site) w - signal (markTime z,z.lower.site) w

omit [AddCommGroup X] in
theorem mark_lt : markTime z ≤ t₀ ↔ max z.lower.lo.val z.upper.lo.val < t₀.val := by
  simp only [markTime,max_le_iff,Fin.le_def,Span.time,Fin.val_zero]
  omega

end Pulse
end AH.Census.Group
