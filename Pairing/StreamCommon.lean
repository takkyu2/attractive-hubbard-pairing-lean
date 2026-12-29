module

public import Pairing.StreamSignal
public import Pairing.PulseReady
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single representative event for both legs of each accepted jump -/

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
local notation "W₀" => Jump e S T b j k h i z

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

structure Common (I : Type) [Fintype I] (T : Record X (side n)) (z : Block X I n) : Prop where
  upper : uncolored I T z.upper
  lower : uncolored I T z.lower
  up : holdsAt z.upper (markTime z,z.upper.site)
  down : holdsAt z.lower (markTime z,z.lower.site)

theorem Jump.when (h₀ : W₀) :
    markTime z ≤ t₀ ↔ pinSlot X I (b.stage i) < t₀ := by
  rw [mark_lt,max_comm,h₀.order]
  rfl

theorem Jump.common (h₀ : W₀) (hs : b.indices ⊆ S) : Common I T z := by
  have ht := h₀.order
  obtain ⟨l,r,l',r',hb,hw,he,hl,rfl⟩ := h₀
  obtain ⟨p,hp⟩ := hw.a.left
  obtain ⟨q,hq⟩ := hw.a.right
  obtain ⟨p',hp'⟩ := hw.d.left
  obtain ⟨q',hq'⟩ := hw.d.right
  refine ⟨⟨p,q,recorded I hb hs hw.a hp hq⟩,⟨p',q',recorded I hb hs hw.d hp' hq'⟩,?_,?_⟩
  · apply holds_iff.mpr
    refine ⟨rfl,lt_of_lt_of_le (Span.loc _ 0).1 (le_max_right _ _),?_⟩
    rw [mark_lt,max_comm,ht]
    have hr := hw.a.bound
    exact pins_strict X I ((hb.lt (l := i) (by omega) hr).mpr (by omega))
  apply holds_iff.mpr
  refine ⟨rfl,lt_of_lt_of_le (Span.loc _ 0).1 (le_max_left _ _),?_⟩
  rw [mark_lt,max_comm,ht]
  have hr := hw.d.bound
  exact pins_strict X I ((hb.lt (l := i) (by omega) hr).mpr (by omega))

theorem Common.effect (hg : Common I T z) (hs : uncolored I T s) :
    gradient (thrust z) s = incidence s z := by
  have hh := holdsAt.derivative hs hg.upper hg.up
  have hl := holdsAt.derivative hs hg.lower hg.down
  have he : incidence s z = unit s z.upper - unit s z.lower := by
    cases z <;> simp [incidence,Placed.upper,Placed.lower]
  rw [he,← hh,← hl]
  simp only [gradient,thrust]
  ring

end Pulse
end AH.Census.Group
