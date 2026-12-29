module

public import Pairing.RetainLift

/-! # One empty slot in each changing bin suffices to transport legibility -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {X I J J' C C' B : Type} {n : ℕ} {e : J ↪ X} {e' : J' ↪ X}
  {F : J → C} {F' : J' → C'} {c : C} {c' : C'} {S P : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J'} {v : Bool} {l : ℕ}
  {K L h : ℕ} {t U β η : ℝ} {V : Finset (Fin (side n))}
local notation "Φ" => projected e S T
local notation "Ψ" => projected e' S T

namespace Retain
variable (r : Retain e e' F F' c c') [Fintype B] [AddCommGroup X] {δ : I → X}
  {d x : ℝ}

variable {a : Arc X I} {u w : Bits J'}
local notation "Ψ₇" => (moving F' c' D Ψ)
include r

variable {A : Finset (Coord n)}
local notation "Φ₈" => (Legible e δ F c D Φ K L h x η)
local notation "Ψ₈" => (Legible e' δ F' c' D Ψ K L h x η)

def spareSlots (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (D : B → Bin n)
    (S : Finset (Coord n)) (T : Record X (side n)) (h : ℕ) (A : Finset (Coord n)) :=
  ∀ b ∈ moving F c D (projected e S T), ∃ k a u v, (D b).slot k ∈ A ∧
    room F c (D b) (projected e S T) k h ∧ Passage e δ F c (D b) (projected e S T) k a u v

local notation "Ψ₀" => (spareSlots e' δ F' c' D S T h A)

omit r in
theorem reserve (hr : Ψ₈) :
    ∃ A : Finset (Coord n), A.card ≤ K ∧ (∀ i ∈ A, Ψ i = none) ∧
      spareSlots e' δ F' c' D S T h A := by
  have hh (b : ↥Ψ₇) := (hr.read.moves b.val).resolve_left (mem_filter.mp b.property).2
  let f (b : ↥Ψ₇) := (D b.val).slot (hh b).choose
  refine ⟨univ.image f,card_image_le.trans ?_,?_,?_⟩
  · simpa only [card_univ,Fintype.card_coe] using
      (show (Ψ₇).card ≤ K from hr.read.count)
  · intro i hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    obtain ⟨a,u,v,_,hp⟩ := (hh b).choose_spec
    exact hp.empty
  intro b hb
  obtain ⟨a,u,v,hw,hp⟩ := (hh ⟨b,hb⟩).choose_spec
  exact ⟨_,_,_,_,mem_image_of_mem f (mem_univ ⟨b,hb⟩),hw,hp⟩

theorem lift_read (hr : Ψ₈) (hw : Ψ₀) (he : ∀ i ∈ A, Φ i = none) : Φ₈ := by
  refine ⟨⟨fun b => r.lift_pins (hr.read.pins b),?_,(card_le_card ?_).trans hr.read.count⟩,?_,?_⟩
  · intro b
    by_cases hs : stays F' c' (D b) Ψ
    · exact .inl (r.lift_quiet hs)
    obtain ⟨k,a,u,v,hk,hu,hv⟩ := hw b (mem_filter.mpr ⟨mem_univ _,hs⟩)
    exact .inr ⟨_,_,_,_,r.lift_space hu,r.lift_move hv (he _ hk)⟩
  · exact fun b hb => mem_filter.mpr ⟨mem_univ b,fun hs =>
      (mem_filter.mp hb).2 (r.lift_quiet hs)⟩
  · obtain ⟨w,hw'⟩ := hr.join
    refine ⟨fun z => r.expand (w z),fun b j hj l p hm => ?_⟩
    obtain ⟨j',hj',rfl⟩ := r.up j hj
    simp only [expand_apply]
    exact hw' b j' hj' l p (r.marks.mpr hm)
  intro b j k hj hk hn
  obtain ⟨j',hj',rfl⟩ := r.up j hj
  obtain ⟨k',hk',rfl⟩ := r.up k hk
  rw [← r.pair]
  exact hr.rates b hj' hk' (fun he => hn (congrArg r.ix he))

end Retain
end AH.Census.Group
