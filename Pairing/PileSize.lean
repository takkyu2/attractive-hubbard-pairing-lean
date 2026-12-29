module

public import Pairing.BundleTiling
public import Pairing.PanelSize

/-! # Volume, charged tile counts and finite upper bounds add over separate catalogs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X] {σ κ : C → Type}
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : ∀ c, σ c → Placed (Depth N (width X I)) X} {E : ∀ c, Finset (σ c)}
  {l r : ∀ c, κ c → σ c} {V : C → Finset X} {c b : C}
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => row A

variable [Fintype C] [∀ c, Fintype (σ c)] {M K : C → ℕ} {s : ℕ}

omit [AddCommGroup X] in
theorem spread_sum (hs : ∀ c, (spread I T (A c) univ).card ≤ M c * s) :
    (spread I T 𝒜 univ).card ≤ (∑ c, M c)*s := by
  have h : spread I T 𝒜 univ ⊆ univ.biUnion (fun c => spread I T (A c) univ) := by
    intro u hu
    obtain ⟨⟨c,j⟩,_,he⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,he⟩⟩
  rw [sum_mul]
  exact (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun c _ => hs c))

theorem charged_sum (hs : ∀ c, (univ.filter fun j => (pieces Λ (A c) j).charged).card ≤ K c) :
    (univ.filter fun j => (pieces Λ 𝒜 j).charged).card ≤ ∑ c, K c := by
  have he : univ.filter (fun j => (pieces Λ 𝒜 j).charged) =
      univ.sigma (fun c => univ.filter (fun j => (pieces Λ (A c) j).charged)) := by
    ext j
    rw [mem_sigma,mem_filter,mem_filter]
    simp only [mem_univ,true_and,pieces,Bundle.row]
  rw [he,card_sigma]
  exact sum_le_sum fun c _ => hs c

end AH.Sweep.Panel.Collection
