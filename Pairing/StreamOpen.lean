module

public import Pairing.StreamConflict
public import Pairing.StreamReturn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A regular hop touches both tracks, and no endpoint can be duplicated -/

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
local notation "d₀" => Fintype.card I

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}
local notation "Y" => dilate t U

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)}
local notation "𝓡" => ordinary A r

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}
local notation "𝓛" => live V a f

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}
local notation "Λ₀" => lines δ t U μ β T₀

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

variable {t₀ t₁ : Stamp (side n) (Sweep.width X I)}

local notation "𝓡₁" => rider D₀ ℓ parts
local notation "𝓗" => overlay F₀ 𝓡₁ Z
local notation "𝓚" => paint I T₀ 𝓗

variable {E₀ : Ends (Node X I (side n))} {u₀ v₀ : Ends.idx E₀ → Strip X I (side n)}

local notation "V₀" => trim G 𝓥
local notation "υ₀" => (fun i : Included D₁ G => Ends.row A₀ (Subtype.val i))
local notation "υ₁" => (fun i : Included D₁ G => Ends.col A₀ (Subtype.val i))
local notation "𝓛₀" => live V₀ υ₀ υ₁
local notation "g₁" => Assembly 𝓚 G V₀ υ₀ υ₁
local notation "g₂" => Providers G V₀ υ₀ υ₁

variable {g₁' : ι ≃ Ω} {y₁ : ι → Option Bool} {orig : ι → Finset (Block X I n)}
local notation "b₁" => Usable I T₀ G C₀ D₀ ℓ base parts F₀ Z

theorem Common.hop {q : ℝ} (h : Common I T z) (hd : Simple δ)
    (hm : nextTo δ z.upper.site z.lower.site)
    (hr : Piece.regular q (z.tile Λ)) : openHop δ T z := by
  obtain ⟨j,hj⟩ := near_src hm
  have he : z.upper.site ≠ z.lower.site := fun e => hd.distinct δ _ j (hj.trans e)
  cases z with
  | quiet s p => exact (he rfl).elim
  | move s d =>
    refine ⟨s,d,rfl,fun e => he (congrArg Span.site e),?_⟩
    rintro (hv|hv)
    · obtain ⟨_,_,hs⟩ := h.upper
      obtain ⟨_,_,hh⟩ := h.lower
      have h₀ := no_link (δ := δ) (t := t) (U := U) (μ := μ) (β := β) hs hh hv
      have hp : 0 < Wick.Clock.overlap ((Λ).submatrix s.pos d.pos) := hr.2.1
      change (Λ).submatrix s.pos d.pos = 0 at h₀
      rw [h₀] at hp
      simp [Wick.Clock.overlap] at hp
    exact hv (.inr hm)

def retained (G : Finset (Strip X I (side n))) (V : Finset (Block X I n)) :=
  ∀ z ∈ V, ∀ s ∈ G, z.leg s → ∀ d, z.leg d → d ∈ G

variable [Fintype ι]

theorem Usable.within (g : b₁) (hr : retained G 𝓥)
    (he : ∀ i, (D₁).col i ∈ covered G → (D₁).row i ∈ covered G) :
    ∀ i s, (𝓛₀ i).leg s → s ∈ G := by
  rintro (i|i) s hs
  · obtain ⟨hi,d,hd,hz⟩ := trim_mem.mp i.property
    exact hr _ hi d hd hz s hs
  change s = (A₀).row i.val ∨ s = (A₀).col i.val at hs
  have ha := g.ends.ends i.val
  rcases hs with rfl|rfl
  · exact (ha.1.iff g.gaps).mp (he _ i.property)
  exact (ha.2.iff g.gaps).mp i.property

theorem Usable.providers (g : b₁) (hr : retained G 𝓥)
    (he : ∀ i, (D₁).col i ∈ covered G → (D₁).row i ∈ covered G)
    (hd : Simple δ) (hm : ∀ z ∈ V₀, nextTo δ z.upper.site z.lower.site)
    (hw : ∀ z ∈ V₀, Common I T₀ z)
    (hq : ∀ z ∈ V₀, Piece.regular (Y^51) (z.tile Λ₀))
    (hg : guarded δ T₀ V₀ υ₀ υ₁) (hc : DistinctEnds υ₀ υ₁) : g₂ :=
  hg.providers hc (fun z hz => (hw z hz).hop hd (hm _ hz) (hq _ hz)) (g.within hr he)

end Pulse
end AH.Census.Group
