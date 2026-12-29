module

public import Pairing.SlabMask
public import Pairing.GateSets
public import Pairing.CatalogSize
import Mathlib.Tactic.Linarith

/-! # Both kinds of exposed gates lie in a bounded set of coarse exterior labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L

open Wick.Clock.ArrayCore Sweep.Beacon
variable [Fintype B] {α₁ α₂ : B} {a₁ a₂ z₀ u v : Fin (side n)}
  {Y₁ Y₂ : Finset X} {l m r d k' a Z₁ : ℕ} {b' θ : ℝ}
  {G : Spectral.Grid δ (side l)} {Z Z' : Finset (Label m X)}
  {M : ℕ} {ν H D₀ R : ℝ} {i : I}
local notation "Y" => dilate t U
local notation "M₀" => spacetime δ t U μ β i T
local notation "r₁" => origin Λ 𝒜
local notation "c₁" => position Λ 𝒜

def incidentSites (δ : I → X) (V : Finset X) :=
  (gates V (head δ)).image (tail δ) ∪ (gates V (tail δ)).image (head δ)

omit [Fintype B] in
theorem incident_card (δ : I → X) (V : Finset X) :
    (incidentSites δ V).card ≤ V.card * (2*Fintype.card I+1) + V.card * (2*Fintype.card I+1) := by
  apply (card_union_le ..).trans
  exact Nat.add_le_add (card_image_le.trans (gates_size δ _ (.inl rfl) V))
    (card_image_le.trans (gates_size δ _ (.inr rfl) V))

variable [Fintype J]
local notation "𝓥" => (Finset.image e (sites F c))
local notation "𝓖" => incidentSites δ 𝓥
local notation "𝓢" => slab m k' d r 𝓖

omit [Fintype B] in
theorem rim_card (hw : Group.width F M) :
    (𝓢).card ≤ (r/k' + 1 - d/k')*(M*(2*Fintype.card I+1)+M*(2*Fintype.card I+1)) := by
  have h : (𝓥).card ≤ M := card_image_le.trans (hw c)
  have hv := Nat.mul_le_mul_right (2*Fintype.card I+1) h
  exact (slab_card ..).trans (Nat.mul_le_mul_left _ ((incident_card ..).trans (Nat.add_le_add hv hv)))

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m k' a Z₁ b')
include z

theorem Survey.chemical : |μ + U/2| ≤ t := by
  have hl : 48*degree (Fintype.card I) ≤ Y := by
    have hi : (Fintype.card I:ℝ) ≤ 3 := by exact_mod_cast z.hi
    unfold degree
    linarith only [hi,z.hy]
  have h := small_parameters z.ht z.hU (dilate_spec z.ht z.hU) z.hn z.hv hl
  rw [z.hμ]
  exact (le_mul_of_one_le_right (abs_nonneg _) h.1).trans h.2.2.2

theorem Survey.rim (hp₀ : Prepared e δ F c S D T K L h t U β η)
    (hs : ∀ v : Fin (side n), Wire.zIndex n v ∈ S → d ≤ v.val ∧ v.val ≤ r) :
    perimeter m k' M₀ r₁ c₁ ⊆ 𝓢 := by
  have g : Scan e δ F c S D T K L h := ⟨z.hd,z.band.fill.1,hp₀.clean.read⟩
  have ht : Tiled Φ₀ Λ 𝒜 := g.tiled
  intro y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  rcases (mem_filter.mp hu).2 with hx|hx
  · obtain ⟨_,w,j,l,_,rfl,hj⟩ := left_gate ht z.ht z.hβ z.chemical hx
    obtain ⟨hw,p,hp,he⟩ := g.support l _ hj
    obtain ⟨h₁,h₂⟩ := hs w hw
    apply in_slab z.he₁ z.hk (by rw [gateSlot,stage_clock]; exact h₁)
      (by rw [gateSlot,stage_clock]; exact h₂)
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,
      mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,he⟩⟩,rfl⟩)
  obtain ⟨_,w,j,l,_,rfl,hj⟩ := right_gate ht z.ht z.hβ z.chemical hx
  obtain ⟨hw,p,hp,he⟩ := g.support l _ hj
  obtain ⟨h₁,h₂⟩ := hs w hw
  apply in_slab z.he₁ z.hk (by rw [gateSlot,stage_clock]; exact h₁)
    (by rw [gateSlot,stage_clock]; exact h₂)
  exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,
    mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,he⟩⟩,rfl⟩)

end AH.Census.Group
