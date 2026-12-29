module

public import Pairing.RowSet
public import Pairing.UnchangedTile

/-! # Common interior row and column sets for edits with a covered buffer -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {B : Type} [Fintype B] {D : B → Bin n} {S : Finset (Coord n)}
  {L : ℕ} {i k : B} {l r : ℕ} {v u w : Fin (side n)}

variable {X J C : Type} {e : J ↪ X} {F : J → C} {c : C} {T : Record X (side n)}
  {j : J} {p q : Bool}
local notation "Φ" => projected e S T

variable {I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {δ : I → X}
  {K h : ℕ} {t U μ β : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
open Wick.Clock.ArrayCore

variable {T' : Record X (side n)} {χ : Node X I (side n) → ℝ} {m : ℕ}
  {s d : Strip X I (side n)}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "𝒜₂" => display e I F c S D T' L


theorem Scan.column_subset {a : ℝ} (ha : Scan e δ F c S D T K L h)
    (hr : ∀ z, Piece.regular a (pieces Λ 𝒜 z))
    (g : sameClock T T') (hv : changesIn I T T' χ)
    (hp : deep δ T' (origin Λ₂ 𝒜₂) (position Λ₂ 𝒜₂) L m χ) :
    Set.range (position Λ 𝒜) ⊆ Set.range (position Λ₂ 𝒜₂) := by
  rintro _ ⟨⟨⟨z,hz⟩,i⟩,rfl⟩
  have h₀ : z.valid ℛ := ha.valid ⟨z,hz⟩
  have h₁ : Piece.regular a (z.tile Λ) := hr ⟨z,hz⟩
  have h₂ : (foot I T z).card ≤ 4*L := ha.tile_size ⟨z,hz⟩
  change (z.tile Λ).Port at i
  change z.target Λ i ∈ Set.range (position Λ₂ 𝒜₂)
  by_contra hx
  apply hx
  have hz' : availableBlock e F c S D T' L z := by
    cases z with
    | quiet s p =>
      exact preserved_quiet g hv hp hx hz (on_pos s i)
    | move s d =>
      obtain ⟨b,hb,hd⟩ := hz
      apply preserved_move g hv hp hx (ha.layout.sub b) hb hd h₀ h₁ h₂
      change Span.JoinedIdx s d at i
      cases i with
      | inl i => exact .inl (on_pos s i)
      | inr i => exact .inr (on_pos d i)
  rw [← g.same_lines δ t U μ β]
  exact ⟨⟨⟨z,hz'⟩,i⟩,rfl⟩

theorem Scan.same_sets {a a' : ℝ} {K' : ℕ} (ha : Scan e δ F c S D T K L h)
    (hb : Scan e δ F c S D T' K' L h)
    (hr : ∀ z, Piece.regular a (pieces Λ 𝒜 z))
    (hr' : ∀ z, Piece.regular a' (pieces Λ₂ 𝒜₂ z))
    (g : sameClock T T') (hv : changesIn I T T' χ)
    (hp : deep δ T (origin Λ 𝒜) (position Λ 𝒜) L m χ)
    (hp' : deep δ T' (origin Λ₂ 𝒜₂) (position Λ₂ 𝒜₂) L m χ) :
    Set.range (origin Λ 𝒜) = Set.range (origin Λ₂ 𝒜₂) ∧
      Set.range (position Λ 𝒜) = Set.range (position Λ₂ 𝒜₂) := by
  have h₁ := ha.column_subset hr g hv hp'
  have h₂ := hb.column_subset hr' g.swap (hv.swap g) hp
  exact ⟨Set.Subset.antisymm (row_subset ha.tiled hb.tiled hp' h₁ g hv)
    (row_subset hb.tiled ha.tiled hp h₂ g.swap (hv.swap g)),Set.Subset.antisymm h₁ h₂⟩

end AH.Census.Group
