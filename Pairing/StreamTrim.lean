module

public import Pairing.StreamRider
public import Pairing.PulseIncluded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restriction of ordinary moves and their signed incidences to a stock of intervals -/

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
local notation "Δ" => dt (side n)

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

variable {E₀ : Ends (Node X I (side n))} {u₀ v₀ : Ends.idx E₀ → Strip X I (side n)}
def trim (G : Finset (Strip X I (side n))) (V : Finset (Block X I n)) :=
  V.filter fun z => ∃ s ∈ G, z.leg s

local notation "Δ₀" => trim G base
local notation "Δ₁" => trim G V


omit [AddCommGroup X] in
theorem trim_mem : z ∈ Δ₁ ↔ z ∈ V ∧ ∃ s ∈ G, z.leg s := mem_filter

omit [AddCommGroup X] in
theorem keep (hz : z ∈ V) (hs : s ∈ G) (he : z.leg s) : z ∈ Δ₁ :=
  trim_mem.mpr ⟨hz,s,hs,he⟩

omit [AddCommGroup X] in
theorem trim_total (hs : s ∈ G) :
    (∑ z ∈ Δ₁, incidence s z) = ∑ z ∈ V, incidence s z := by
  refine sum_subset (filter_subset ..) ?_
  exact fun z hz hn => untouched fun he => hn (keep hz hs he)

omit [AddCommGroup X] in
theorem trim_join :
    trim G (joinMoves base parts Z) = joinMoves Δ₀ (fun i => trim G (parts i)) Z := by
  ext z
  simp only [trim_mem,joinMoves,mem_union,mem_biUnion]
  constructor
  · rintro ⟨h|⟨i,hi,h⟩,hc⟩
    · exact .inl ⟨h,hc⟩
    exact .inr ⟨i,hi,h,hc⟩
  rintro (⟨h,hc⟩|⟨i,hi,h,hc⟩)
  · exact ⟨.inl h,hc⟩
  exact ⟨.inr ⟨i,hi,h⟩,hc⟩

omit [AddCommGroup X] in
theorem separate.trimmed (h : separate base parts Z) :
    separate Δ₀ (fun i => trim G (parts i)) Z := by
  exact ⟨fun i hi => (h.1 i hi).mono (filter_subset ..) (filter_subset ..),
    fun i hi j hj hn => (h.2 i hi j hj hn).mono (filter_subset ..) (filter_subset ..)⟩

omit [AddCommGroup X] in
theorem trim_whole (h : ∀ z ∈ V, ∃ s ∈ G, z.leg s) : Δ₁ = V :=
  Subset.antisymm (filter_subset ..) (fun _ hz => trim_mem.mpr ⟨hz,h _ hz⟩)

end Pulse
end AH.Census.Group
