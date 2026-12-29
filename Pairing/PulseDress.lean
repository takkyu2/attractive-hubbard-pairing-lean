module

public import Pairing.PulseStock
public import Pairing.Anchor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditions on the individual moves sufficient for a physical cut array -/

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

variable {η : ℝ}
local notation "Y" => dilate t U

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}
local notation "𝓐" => array T G V a f
local notation "𝓙" => forced (κ := κ) T G V

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}
local notation "𝓐₀" => array T (stock A) V a f

variable {u₁ v₁ : κ → Node X I (side n)} {D₁ D₂ : Ends (Node X I (side n))}
  {R₀ : ℝ}
/-- All metric tests can use the initial record. Only pin values and the
inventory of moving pieces change in an insertion. -/
structure Dressing (δ : I → X) (t U μ β : ℝ) (T₀ T : Record X (side n))
    (G : Finset (Strip X I (side n))) (V : Finset (Block X I n))
    (a f : κ → Strip X I (side n)) (u v : κ → Node X I (side n)) (L : ℕ) : Prop where
  clock : sameClock T₀ T
  build : Assembly T G V a f
  from_leg : ∀ i, ∃ k, (a i).pos k = u i
  to_leg : ∀ i, ∃ k, (f i).pos k = v i
  reverse : ∀ i j s d s' d', live V a f i = .move s d → live V a f j = .move s' d' →
    i ≠ j ∨ i ∈ Set.range Sum.inr → unlinkable δ T₀ s d'
  limit : ∀ i, (foot I T₀ (live V a f i)).card ≤ 4*L
  rate : ∀ z ∈ V, Piece.regular ((dilate t U)^51) (z.tile (lines δ t U μ β T₀))

local notation "Φ₀" => Dressing δ t U μ β T₀ T (stock A) V a f u₁ v₁ L
local notation "𝓕" => pieces Λ 𝓐

theorem shift_unlinkable (he : sameClock T₀ T) (hw : unlinkable δ T₀ s d) :
    unlinkable δ T s d := by
  simpa only [unlinkable,he.same_track] using hw

namespace Dressing
variable (g : Dressing δ t U μ β T₀ T G V a f u₁ v₁ L)
include g

theorem empty : Vacancies 𝓐 Λ 𝓙 u₁ v₁ :=
  openings g.build g.from_leg g.to_leg fun i => shift_unlinkable g.clock
    (g.reverse (.inr i) (.inr i) _ _ _ _ rfl rfl (.inr ⟨i,rfl⟩))

theorem alone : isolated δ T 𝓐 :=
  isolation fun i j hij _ _ _ _ hi hj =>
    shift_unlinkable g.clock (g.reverse i j _ _ _ _ hi hj (.inl hij))

theorem valid : ∀ i ∉ Set.range 𝓙, Piece.regular (Y^51) (𝓕 i) := by
  apply Assembly.regular
  rw [← g.clock.same_lines δ t U μ β]
  exact g.rate

omit g [Fintype σ] in
theorem short (g' : Φ₀) (hs : Photo.short T₀ A L) :
    Photo.short T 𝓐₀ L := by
  refine Assembly.small hs g'.clock ?_
  intro i
  rw [← g'.clock.foot_eq]
  exact g'.limit i

end Dressing

end Pulse
end AH.Census.Group
