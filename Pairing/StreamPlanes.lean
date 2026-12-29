module

public import Pairing.StreamOpen
public import Pairing.SocketPlanes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two kinds of terminal leg are distinct, including the possible central cut -/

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
local notation "𝓡" => ordinary A r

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
local notation "A₀" => C₀.links ℓ Z
local notation "D₁" => D₀.links ℓ Z
local notation "𝓥" => joinMoves base parts Z

local notation "ℓ₀" => Fibre.line g₀ y₀

variable {t₀ t₁ : Stamp (side n) (Sweep.width X I)}

local notation "𝓡₁" => rider D₀ ℓ parts
local notation "𝓗" => overlay F₀ 𝓡₁ Z
local notation "𝓚" => paint I T₀ 𝓗

variable {E₀ : Ends (Node X I (side n))} {u₀ v₀ : Ends.idx E₀ → Strip X I (side n)}

local notation "V₀" => trim G 𝓥
local notation "υ₀" => (fun i : Included D₁ G => Ends.row A₀ (Subtype.val i))
local notation "υ₁" => (fun i : Included D₁ G => Ends.col A₀ (Subtype.val i))
local notation "g₁" => Assembly 𝓚 G V₀ υ₀ υ₁

variable {g₁' : ι ≃ Ω} {y₁ : ι → Option Bool} {orig : ι → Finset (Block X I n)}

variable [Fintype ι]

omit [AddCommGroup X] in
theorem distinct_links
    (h : C₀.Planes) (hw : singly y₀) (hc : ∀ b, C₀.gain b ≠ C₀.loss b)
    (hl : ℓ = ℓ₀) : DistinctEnds (A₀).row (A₀).col := by
  subst ℓ
  refine ⟨h.toDistinct.up_inj hw _ _,h.toDistinct.down_inj hw _ _,?_⟩
  intro i j
  change C₀.up ℓ₀ Z i.val ≠ C₀.down ℓ₀ Z j.val
  rw [Socket.up,Socket.down]
  by_cases hi : i.val ∈ Z
  · rw [ite_eq_left hi]
    by_cases hj : j.val ∈ Z
    · rw [ite_eq_left hj]
      have he : i.val = j.val :=
        singly.unique hw ((Socket.uses hi).mp i.property) ((Socket.uses hj).mp j.property)
      rw [he]
      exact hc _
    rw [ite_eq_right hj]
    exact (h.first _ _).symm
  rw [ite_eq_right hi]
  by_cases hj : j.val ∈ Z
  · rw [ite_eq_left hj]
    exact h.last _ _
  rw [ite_eq_right hj]
  exact (h.cut _ _).symm

omit [AddCommGroup X] in
theorem selected_links
    (h : C₀.Planes) (hw : singly y₀) (hc : ∀ b, C₀.gain b ≠ C₀.loss b)
    (hl : ℓ = ℓ₀) : DistinctEnds υ₀ υ₁ := by
  have hd := distinct_links (Z := Z) h hw hc hl
  exact ⟨fun _ _ h => Subtype.ext (hd.up h),fun _ _ h => Subtype.ext (hd.down h),
    fun i j => hd.cross i.val j.val⟩

end Pulse
end AH.Census.Group
