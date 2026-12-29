module

public import Pairing.PulseInner
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local data for evaluating the log weight without a choice of order -/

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
local notation "ℛ₂" => finePins I T'
local notation "Λ" => lines δ t U μ β T
local notation "𝓒" => Set.range (position M A)

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}
local notation "Λ₂" => lines δ t U μ β T'

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}
local notation "𝓡" => ordinary A r
local notation "q₁" => Beacon.quoteCost δ t U μ β T A r
local notation "q₂" => Beacon.quoteCost δ t U μ β T' A' r'

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {u₁ v₁ : κ → Node X I (side n)} {D₁ D₂ : Ends (Node X I (side n))}
  {R₀ : ℝ}

variable {w w' : Node X I (side n)}
  {m : ℕ}

variable {l₀ l₁ : Included D₁ G → Strip X I (side n)}
  {l₂ l₃ : Included D₂ G → Strip X I (side n)}
local notation "𝓘" => Included D₁ G
local notation "𝓩" => array T G V l₀ l₁
local notation "𝓩₂" => array T' G V' l₂ l₃
local notation "𝓡₀" => origin Λ 𝓩
local notation "𝓒₀" => position Λ 𝓩
local notation "𝓡₃" => origin Λ₂ 𝓩₂
local notation "𝓒₃" => position Λ₂ 𝓩₂

variable {S₀ : Finset (Beacon.Label m X)} {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
  {k₁ : ℕ}

variable {l : ℕ} {W : Finset (Beacon.Label m X)} {p₀ : Bool → Beacon.Label m X}
  {b₀ H : ℝ} {M₀ : ℕ} {R : Finset (Coord n)} {i₀ : I}

def massCost (δ : I → X) (t U μ β : ℝ) (T : Record X (side n)) (A : σ → Block X I n)
    (V : Finset (Block X I n)) :=
  (∑ z ∈ V, wages (lines δ t U μ β T) z) + 2*mainCost δ t U μ β T A

theorem price_eq [LinearOrder σ] [Fintype κ] (ht : Tiled ℛ Λ A) (hv : ordinary A r = V) :
    2*q₁ = massCost δ t U μ β T A V := by rw [quote ht,hv]; rfl

theorem slope [LinearOrder σ] [LinearOrder τ] [Fintype κ] [Fintype κ']
    (ht : Tiled ℛ Λ A) (ht' : Tiled ℛ₂ Λ₂ A')
    (hv : ordinary A r = V) (hv' : ordinary A' r' = V') :
    2*(q₂ - q₁) = massCost δ t U μ β T' A' V' - massCost δ t U μ β T A V := by
  rw [mul_sub,price_eq ht hv,price_eq ht' hv']

namespace InteriorMove

variable (g : InteriorMove δ t U μ β T₀ T G V D₁ l₀ l₁ L)
  (g' : InteriorMove δ t U μ β T₀ T' G V' D₂ l₂ l₃ L)
include g g'

theorem aligned (h : Function.Injective D₁.row) (h' : Function.Injective D₂.row)
    (hr : Set.range 𝓡₀ = Set.range 𝓡₃) (hc : Set.range 𝓒₀ = Set.range 𝓒₃)
    (hh : ∀ u v, D₁.port u v ∨ D₂.port u v → χ u = χ v)
    (he : ∀ u v, χ u ≠ 0 → (D₁.port u v ↔ D₂.port u v)) :
    Ends.Tied D₁ D₂ 𝓡₀ 𝓒₀ χ := by
  refine ⟨h,h',?_,hh,he⟩
  rintro x y (hp|hp)
  · exact g.closed hp
  rw [hr,hc]
  exact g'.closed hp

omit g' in
theorem count (hk : V.card + Fintype.card 𝓘 ≤ K) :
    (univ.filter fun i => (pieces Λ 𝓩 i).charged).card ≤ K :=
  (g.use.build.count (M := Λ)).le.trans hk

end InteriorMove

end Pulse
end AH.Census.Group
