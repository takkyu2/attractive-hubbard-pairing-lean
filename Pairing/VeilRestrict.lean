module

public import Pairing.VeilWind
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A planar slice inherits the same witness cost from a larger metric space -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

variable {δ : B → B → ℕ} (f : B → C)

def carry (s : Spot B) : Spot C := (s.1,f s.2)

theorem image_pack (he : ∀ b b', δ b b' ≤ d (f b) (f b')) {R : Finset (Spot B)}
    (h : pack δ R) : pack d (R.image (carry f)) := by
  intro s hs t ht hh
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  exact lt_of_lt_of_le (h _ ha _ hb (ne_of_apply_ne (carry f) hh)) (he _ _)

theorem Rare.restrict {f : B → C} (h : Rare μ d X p) (hi : Injective f)
    (he : ∀ b b', δ b b' ≤ d (f b) (f b')) {Y' : Ω → Finset B}
    (hs : ∀ o b, b ∈ Y' o → f b ∈ X o) : Rare μ δ Y' p := by
  obtain ⟨E,k,hc,hj⟩ := h
  refine ⟨fun o s => E o (carry f s),k,⟨fun _ _ hh => hc.bound _ _ hh,
    fun o b hb => hc.covers _ _ (hs _ _ hb)⟩,?_⟩
  intro R hr
  have hp := hj _ (image_pack f he hr)
  have hc' : Injective (carry f) := fun _ _ ht =>
    Prod.ext (Prod.mk.inj ht).1 (hi (Prod.mk.inj ht).2)
  rw [fee,prod_image hc'.injOn] at hp
  refine le_trans (μ.mono ?_) hp
  intro o
  refine bit_mono fun hv _ hi => ?_
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact hv a ha

end AH.Veil
