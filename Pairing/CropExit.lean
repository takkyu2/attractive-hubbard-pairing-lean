module

public import Pairing.CropFlat

/-! # First change of site and first exit in either orientation of a component -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation


variable {X σ : Type} {r : σ → σ → Prop} {x y : σ → X}
  {i j k : σ} {f : σ → ℕ} {S Z : Finset X}

namespace Segment

local notation "p" => ReflTransGen r
variable (h : ∀ a b, r a b → y a = x b) (hf : ∀ a b, r a b → f a < f b)

variable [Fintype σ]
include h hf

theorem first_change (u : p i j) (hj : x j ≠ y j) :
    ∃ a, p i a ∧ p a j ∧ x a = x i ∧ x a ≠ y a := by
  obtain ⟨a,ha,hmin⟩ := exists_min_image
    (univ.filter fun a => p i a ∧ p a j ∧ x a ≠ y a) f
    ⟨j,mem_filter.mpr ⟨mem_univ _,u,.refl,hj⟩⟩
  obtain ⟨_,ha,hb,he⟩ := mem_filter.mp ha
  refine ⟨a,ha,hb,Eq.symm (flat_before h hf ha ?_),he⟩
  intro b hb' ha' hn
  by_contra hne
  exact ((order hf ha').resolve_left hn).not_ge
    (hmin b (mem_filter.mpr ⟨mem_univ _,hb',ha'.trans hb,hne⟩))

theorem first_exit (u : p i j) (hi : x i ∈ S) (hj : ¬(x j ∈ S ∧ y j ∈ S)) :
    ∃ a b, p i a ∧ p a b ∧ p b j ∧ x a = x i ∧ y b ∉ S ∧ x a ≠ y a ∧ x b ≠ y b ∧
      ∀ z, p a z → p z b → x z ∈ S := by
  obtain ⟨b,hb,hmin⟩ := exists_min_image
    (univ.filter fun a => p i a ∧ p a j ∧ ¬(x a ∈ S ∧ y a ∈ S)) f
    ⟨j,mem_filter.mpr ⟨mem_univ _,u,.refl,hj⟩⟩
  obtain ⟨_,hb,hb',he⟩ := mem_filter.mp hb
  have inside (z) (hz : p i z) (hz' : p z b) : x z ∈ S := by
    rcases hz.cases_tail with e|⟨l,hl,hl'⟩
    · rw [e]; exact hi
    rw [← h l z hl']
    by_contra hn
    exact ((hf l z hl').trans_le (mono hf hz')).not_ge
      (hmin l (mem_filter.mpr ⟨mem_univ _,hl,(hz'.trans hb').head hl',fun h => hn h.2⟩))
  have h₀ : y b ∉ S := fun e => he ⟨inside b hb .refl,e⟩
  have h₁ : x b ≠ y b := fun e => h₀ (e ▸ inside b hb .refl)
  obtain ⟨a,ha,h',hx,hy⟩ := first_change h hf hb h₁
  exact ⟨a,b,ha,h',hb',hx,h₀,hy,h₁,fun z hz => inside z (ha.trans hz)⟩

end Segment
end AH.Wick.Clock
