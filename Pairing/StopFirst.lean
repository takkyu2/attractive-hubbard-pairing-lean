module

public import Pairing.StopFront

/-! # Finite first-hit partitions without a cost for the number of possible times -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Stopping
open Records

variable {B V : Type} {S T : Finset B} {w w' : B → V}
  {P Q : B → V → ℝ}

variable {𝒮 : Finset (Finset B)} (v₀ : V)
  {F : Finset B → (B → V) → Prop}

def Ordered (𝒮 : Finset (Finset B)) := ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S

def Local (F : Finset B → (B → V) → Prop) :=
  ∀ S w w', (∀ b ∈ S, w b = w' b) → F S w → F S w'

def stopped (𝒮 : Finset (Finset B)) (F : Finset B → (B → V) → Prop)
    (p : Stem B V) :=
  p.1 ∈ 𝒮 ∧ F p.1 p.2 ∧ (∀ T ∈ 𝒮, T ⊂ p.1 → ¬ F T p.2) ∧ ∀ b ∉ p.1, p.2 b = v₀

theorem minimal_hit {p p' : Stem B V} (hf : Local F)
    (hp : stopped v₀ 𝒮 F p) (hp' : stopped v₀ 𝒮 F p') (h : p.1 ⊆ p'.1)
    (ha : agrees p w) (ha' : agrees p' w) : p = p' := by
  have he : p.1 = p'.1 := by
    by_contra hn
    exact hp'.2.2.1 _ hp.1 (ssubset_of_subset_of_ne h hn)
      (hf _ _ _ (fun b hb => (ha b hb).symm.trans (ha' _ (h hb))) hp.2.1)
  refine Prod.ext he (funext fun b => ?_)
  by_cases hb : b ∈ p.1
  · exact (ha _ hb).symm.trans (ha' _ (h hb))
  exact (hp.2.2.2 b hb).trans (hp'.2.2.2 b (he ▸ hb)).symm

variable [Fintype B] [Fintype V]

def first (𝒮 : Finset (Finset B)) (F : Finset B → (B → V) → Prop) :=
  univ.filter (stopped v₀ 𝒮 F)

theorem first_front (hc : Ordered 𝒮) (hf : Local F) : Front (first v₀ 𝒮 F) := by
  intro p hp p' hp' w ha ha'
  have h := (mem_filter.mp hp).2
  have h' := (mem_filter.mp hp').2
  rcases hc _ h.1 _ h'.1 with e|e
  · exact minimal_hit v₀ hf h h' e ha ha'
  exact (minimal_hit v₀ hf h' h e ha' ha).symm

theorem first_hit (hf : Local F) (w : B → V) :
    present (first v₀ 𝒮 F) w ↔ ∃ S ∈ 𝒮, F S w := by
  constructor
  · rintro ⟨p,hp,ha⟩
    have h := (mem_filter.mp hp).2
    exact ⟨_,h.1,hf _ _ _ (fun b hb => (ha b hb).symm) h.2.1⟩
  rintro ⟨T,hT,ht⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (𝒮.filter fun S => F S w) Finset.card
    ⟨T,mem_filter.mpr ⟨hT,ht⟩⟩
  let w' (b : B) := if b ∈ S then w b else v₀
  have he (b) (hb : b ∈ S) : w b = w' b := (ite_eq_left hb).symm
  have hh := mem_filter.mp hS
  refine ⟨(S,w'),mem_filter.mpr ⟨mem_univ _,hh.1,hf S w w' he hh.2,?_,?_⟩,he⟩
  · intro U hU hs hu
    exact (card_lt_card hs).not_ge (hm U (mem_filter.mpr
      ⟨hU,hf _ _ _ (fun b hb => (he b (hs.1 hb)).symm) hu⟩))
  exact fun _ hb => ite_eq_right hb

end AH.Census.Stopping
