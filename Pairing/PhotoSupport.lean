module

public import Pairing.PhotoBorder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Space and time support of the error in splitting the exponent -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}

local notation "ℬ" => affected δ T T' L

variable [Fintype σ] [Fintype τ]

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {W V V' : Film X n} {S' : Finset (Coord n)} {P : Finset X}

local notation "Ω" => rim S S' L

local notation "𝕎" => Limited δ T T' L W
local notation "𝕍" => Crop δ T T' L W S V
local notation "𝕍₂" => Crop δ T T' L W S' V'

def localized (δ : I → X) (T T' : Record X (side n)) (S : Finset (Coord n)) (P : Finset X) :=
  ∀ x v, switched T T' x v → Wire.zIndex n v ∈ S ∧ ∀ y, adjacent δ x y → y ∈ P


omit [Fintype X] [Fintype I] in
theorem localized.place (hl : localized δ T T' S P) (g : sameClock T T') (hx : ℬ x u) :
    x ∈ P ∧ ∃ v, near L u v ∧ Wire.zIndex n v ∈ S := by
  obtain ⟨y,hy,he⟩ := hx
  obtain ⟨v,hv,hs⟩ := conflict g hy
  exact ⟨(hl y v hs).2 x he,v,hv,(hl y v hs).1⟩

omit [Fintype X] [Fintype I] in
theorem Limited.quiet (h : 𝕎) (hx : ¬ ℬ x u) : W.one x u = 0 :=
  of_not_not fun hn => hx (h.first x u hn)

omit [Fintype X] [Fintype I] in
theorem Limited.still (h : 𝕎) {r : X × X} (hx : ¬ (ℬ r.1 u ∧ ℬ r.2 u)) : W.two r u = 0 :=
  of_not_not fun hn => hx (h.both r u hn)

omit [Fintype X] [Fintype I] in
theorem off_time (hh : 𝕎) (ha : 𝕍) (hb : 𝕍₂) (g : sameClock T T') (hl : localized δ T T' (S ∪ S') P)
    (hd : Disjoint S S') (hu : u ∉ Ω) :
    (∀ x, W.one x u - V.one x u - V'.one x u = 0) ∧
    (∀ r, W.two r u - V.two r u - V'.two r u = 0) := by
  rcases cases_off hu hd with ⟨hi,ho⟩|⟨hi,ho⟩|hn
  · obtain ⟨h₁,h₂⟩ := ha.exactAt u hi
    obtain ⟨h₃,h₄₀⟩ := hb.off u ho
    simp [h₁,h₂,h₃,h₄₀]
  · obtain ⟨h₁,h₂⟩ := hb.exactAt u hi
    obtain ⟨h₃,h₄₀⟩ := ha.off u ho
    simp [h₁,h₂,h₃,h₄₀]
  have hx (x : X) : ¬ ℬ x u := by
    intro he
    obtain ⟨v,hv,hv'⟩ := (hl.place g he).2
    exact hn v hv hv'
  have hr (r : X × X) : ¬ (ℬ r.1 u ∧ ℬ r.2 u) := fun h => hx _ h.1
  exact ⟨fun x => by rw [hh.quiet (hx x),ha.limited.quiet (hx x),hb.limited.quiet (hx x)]; simp,
    fun r => by rw [hh.still (hr r),ha.limited.still (hr r),hb.limited.still (hr r)]; simp⟩

omit [Fintype X] [Fintype I] in
theorem off_site (hh : 𝕎) (ha : 𝕍) (hb : 𝕍₂) (g : sameClock T T') (hl : localized δ T T' (S ∪ S') P)
    (hx : x ∉ P) : W.one x u - V.one x u - V'.one x u = 0 := by
  have he : ¬ ℬ x u := fun h => hx (hl.place g h).1
  rw [hh.quiet he,ha.limited.quiet he,hb.limited.quiet he]
  simp

omit [Fintype X] [Fintype I] in
theorem off_pair (hh : 𝕎) (ha : 𝕍) (hb : 𝕍₂) (g : sameClock T T') (hl : localized δ T T' (S ∪ S') P)
    {r : X × X} (hr : r ∉ P ×ˢ P) : W.two r u - V.two r u - V'.two r u = 0 := by
  have he : ¬ (ℬ r.1 u ∧ ℬ r.2 u) :=
    fun h => hr (mem_product.mpr ⟨(hl.place g h.1).1,(hl.place g h.2).1⟩)
  rw [hh.still he,ha.limited.still he,hb.limited.still he]
  simp

end Photo
end AH.Census.Group
