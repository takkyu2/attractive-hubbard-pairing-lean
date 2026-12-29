module

public import Pairing.MatchTiles
public import Pairing.RowSet

/-! # The covered region and its guard are unchanged under a new pairing of intervals -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
variable {τ : Type} {T' : Record X N}
  {A' : τ → Placed (Depth N (width X I)) X}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "r₂" => origin Λ₂ A'
local notation "c₂" => position Λ₂ A'

variable {χ : Node X I N → ℝ} {L k : ℕ}

private theorem ranges {α γ Y : Type} [Fintype α] [Fintype γ] {r c : α → Y} {u v : γ → Y}
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (he : Set.range c = Set.range v) (hi : Set.range u ⊆ Set.range r) :
    Set.range r = Set.range u := by
  have eq : univ.image c = univ.image v := by
    ext z
    simpa only [mem_image,mem_univ,true_and,Set.mem_range] using Set.ext_iff.mp he z
  have hf : Fintype.card α = Fintype.card γ := by
    simpa only [card_image_of_injective _ hc,card_image_of_injective _ hv,card_univ] using
      congrArg Finset.card eq
  have hu' : univ.image u ⊆ univ.image r := by
    intro z hz
    simp only [mem_image,mem_univ,true_and] at hz ⊢
    exact hi hz
  have hq := eq_of_subset_of_card_le hu' (by
    rw [card_image_of_injective _ hr,card_image_of_injective _ hu,card_univ,card_univ,hf])
  ext z
  simpa only [mem_image,mem_univ,true_and,Set.mem_range] using Finset.ext_iff.mp hq.symm z

theorem retile [Fintype σ] [Fintype τ]
    (hh : Tiled ℛ Λ A) (hh' : Tiled ℛ₂ Λ₂ A')
    (hp : deep δ T r₁ c₁ L k χ) (g : sameClock T T') (hd : changesIn I T T' χ)
    (hc : ∀ s, carried A s ↔ carried A' s) :
    Set.range r₁ = Set.range r₂ ∧ Set.range c₁ = Set.range c₂ ∧
      deep δ T' r₂ c₂ L k χ := by
  have he : Set.range c₁ = Set.range c₂ := same_columns hc
  have hr := ranges hh.row_inj hh.column_inj hh'.row_inj hh'.column_inj he
    (row_subset hh' hh hp he.symm.subset g.swap (hd.swap g))
  refine ⟨hr,he,?_⟩
  intro z hz
  obtain ⟨f,hf,hz,h⟩ := hp z hz
  refine ⟨f,hf,hz,fun v hv => ?_⟩
  rw [← hr,← he]
  apply h
  unfold radius at hv ⊢
  rw [g.same_age I]
  exact hv

end AH.Sweep.Panel
