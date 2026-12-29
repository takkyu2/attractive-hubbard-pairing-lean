module

public import Pairing.Mask
import Mathlib.Tactic.Linarith

/-! # A closed selection pins the same sites on both sides of an unmarked step -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wire

theorem circuit_images {E V : Type} (g : Network E V) {F : Finset E} [DecidableEq V]
    (hi : Set.InjOn g.dst F) (hf : tips g F = ∅) : F.image g.dst = F.image g.src := by
  have hsub : F.image g.dst ⊆ F.image g.src := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    by_contra he
    have hh : i ∈ tips g F := (tip g).mpr ⟨h,fun j hj e => he (mem_image.mpr ⟨j,hj,e⟩)⟩
    rw [hf] at hh
    exact notMem_empty _ hh
  exact eq_of_subset_of_card_le hsub (card_image_le.trans_eq (card_image_of_injOn hi).symm)

variable {n : ℕ} {X I W : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Fintype W]
  {r : Rays n X W} {δ : I → X} {F : Finset (Edge n X I W)} {ω : History n X I}
  {k : Coord n} (h : Traffic r δ (active ω.2) (current ω.1)) (hw : F ⊆ sel ω)
  (hc : tips (net r δ) F = ∅) (hf : ∀ i, k ≠ r.first i) (hl : ∀ i, k ≠ r.last i) (hu : ¬ forced F k)
local notation "E" => Edge n X I W

include h hw hc hf hl hu
theorem through (x : X) (s : Bool) :
    enter (k,x) s ∈ F ↔ leave (k,x) s ∈ F := by
  have he : F.image (dst r δ) = F.image (src r) :=
    circuit_images (net r δ) ((flow_inj h).mono hw) hc
  let z := (k,x)
  constructor
  · intro hi
    have ha : (k,x) ∈ F.image (dst r δ) := mem_image.mpr ⟨_,hi,dst_enter r δ _ _⟩
    rw [he] at ha
    obtain ⟨j,hj,hj'⟩ := mem_image.mp ha
    rcases out_cases h (hw hj) hj' with ⟨e,q⟩|⟨e,q⟩|⟨a,_⟩
    · cases s
      · exact e ▸ hj
      have hq : current ω.1 z = -1 := (vert_mem h z true).mp (hw hi)
      change current ω.1 z = 1 at q
      linarith only [q,hq]
    · cases s
      · have hq : current ω.1 (prev z) = 1 := (vert_mem h (prev z) false).mp (hw hi)
        change current ω.1 (prev z) = -1 at q
        linarith only [q,hq]
      exact e ▸ hj
    rcases j with j|⟨⟨u,y⟩,m⟩|i
    · exact False.elim (h.only _ a)
    · have hu' : u = k := congrArg Prod.fst hj'
      exact False.elim (hu ⟨y,m,hu' ▸ hj⟩)
    exact False.elim (hf i (congrArg Prod.fst hj').symm)
  intro hi
  have ha : (k,x) ∈ F.image (src r) := mem_image.mpr ⟨_,hi,src_leave r _ _⟩
  rw [← he] at ha
  obtain ⟨j,hj,hj'⟩ := mem_image.mp ha
  rcases in_cases h (hw hj) hj' with ⟨e,q⟩|⟨e,q⟩|⟨a,_⟩
  · cases s
    · exact e ▸ hj
    have hq : current ω.1 (prev z) = -1 := (vert_mem h (prev z) true).mp (hw hi)
    change current ω.1 (prev z) = 1 at q
    linarith only [q,hq]
  · cases s
    · have hq : current ω.1 z = 1 := (vert_mem h z false).mp (hw hi)
      change current ω.1 z = -1 at q
      linarith only [q,hq]
    exact e ▸ hj
  rcases j with j|⟨⟨u,y⟩,m⟩|i
  · exact False.elim (h.only _ a)
  · have hu' : u = k := congrArg Prod.fst hj'
    exact False.elim (hu ⟨y,m,hu' ▸ hj⟩)
  exact False.elim (hl i (congrArg Prod.fst hj').symm)

theorem marks_eq : marked F (k-1) = marked F k := by
  ext ⟨x,s⟩
  rw [marked_mem,marked_mem]
  cases s
  · exact through h hw hc hf hl hu x false
  exact (through h hw hc hf hl hu x true).symm

end AH.Wire
