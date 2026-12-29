module

public import Pairing.SubTape

/-! # Restriction to a subfamily preserves all regularity tests -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {J X I C : Type} [AddCommGroup X] {e : J ↪ X} {δ : I → X}
  {F : J → C} {c : C} {n : ℕ} {b : Bin n} {R R' : Tape n J}
  {L h K : ℕ} {x η t U β D₀ : ℝ}

variable {A B : Type} [Fintype A] [Fintype B] {D : B → Bin n}
  {D' : A → Bin n} {f : A → B} {S S' : Finset (Coord n)} {T : Record X (side n)}
local notation "𝖣₀" => (D ∘ f)
local notation "𝖱₀" => (projected e S T)
local notation "𝖱₁" => (projected e S' T)

theorem Legible.piece (hl : Legible e δ F c D R K L h x η)
    (hi : Function.Injective f) (he : ∀ b, EqualOnBin (D (f b)) R R') :
    Legible e δ F c 𝖣₀ R' K L h x η := by
  refine ⟨⟨fun b => (he b).frequent_iff.mp (hl.read.pins _),
    fun b => (he b).read (hl.read.moves _),?_⟩,?_,?_⟩
  · refine (card_le_card_of_injOn f ?_ hi.injOn).trans hl.read.count
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _,fun hs =>
      (mem_filter.mp hb).2 ((he b).stays_iff.mp hs)⟩
  · obtain ⟨w,hw⟩ := hl.join
    exact ⟨w,fun b j hj l p hp => hw _ j hj l p (((he b).marks _ _ _).mpr hp)⟩
  intro b j k hj hk hn
  simpa only [Function.comp_apply,(he b).pairs] using hl.rates (f b) hj hk hn

omit [Fintype A] [Fintype B] [AddCommGroup X] in
theorem match_on (hs : b.indices ⊆ S) (hu : b.indices ⊆ S') :
    EqualOnBin b 𝖱₀ 𝖱₁ := by
  intro i hi
  simp only [projected,readout,shown,hs hi,hu hi,ite_true]

end AH.Census.Group
