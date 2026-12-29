module

public import Pairing.ExteriorKey

/-! # Subtract the observed row occupations with no multiplicity factor -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}
local notation "π₀" => pinSlot X I
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
local notation "𝒪" => overlay φ layer Z
variable {r : Route X I A A'} {D : Finset X} {tag : Option Bool}
    {rows : ι → Route X I A A'} {s₁ : ι → Option Bool} {β₁ : ι → X}
    {S₁ S₂ : Finset (Coord n)}
local notation "𝕄" => manifestAt A A' δ T' mid
local notation "𝕀" => Finset.image α Z
local notation "𝕃" => countedAt A A' S₁ S₂ δ T' mid
local notation "𝕂" => stripRows A A' S₁ S₂ δ T' mid
local notation "𝙎" => enrolled A A' δ mid

theorem strip_image (he : ∀ i ∈ Z, 𝕄 (α i) = some (s₁ i,β₁ i,rows i))
    (hg : Injective α) (hc : sameClock T T') (hp : pinned I T' 𝒪)
    (hf : ∀ i ∈ Z, Follows S₁ S₂ δ (α i) (rows i) (layer i)) :
    𝕂 𝕀 = paint I T φ := by
  rw [paint_same hc]
  funext v
  cases hv : T' v with
  | none => simp [stripRows,paint,hv]
  | some z =>
    obtain ⟨x,p⟩ := z
    have h₁ := hp (π₀ v) x p ((fine_some I T').mpr ⟨_,rfl,hv⟩)
    have h₂ : (∑ y ∈ 𝕀, 𝕃 y v x) = ∑ i ∈ Z, layer i (π₀ v,x) := by
      rw [sum_image (hg.injOn)]
      exact sum_congr rfl fun i hi => (hf i hi).count (he i hi) v x
    simp only [stripRows,paint,hv,Option.map_some,h₁,h₂,overlay,add_sub_cancel_right]

theorem exterior_image {test : PinTest X I B C} {mode : Option Bool}
    (hs : ∀ x, 𝙎 test mode T' x ↔ x ∈ 𝕀)
    (he : ∀ i ∈ Z, 𝕄 (α i) = some (s₁ i,β₁ i,rows i))
    (hg : Injective α) (hc : sameClock T T') (hp : pinned I T' 𝒪)
    (hf : ∀ i ∈ Z, Follows S₁ S₂ δ (α i) (rows i) (layer i)) :
    exteriorKey A A' S₁ S₂ δ mid test mode T' = (𝕀,Z.image β₁,paint I T φ) := by
  have hh : univ.filter (𝙎 test mode T') = 𝕀 := by
    ext x; simp [hs]
  unfold exteriorKey
  rw [hh]
  exact congrArg (Prod.mk 𝕀) (Prod.ext (finish_image he) (strip_image he hg hc hp hf))

end AH.Census.Group.Heat.Motion.Passage
