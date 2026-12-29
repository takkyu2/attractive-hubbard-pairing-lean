module

public import Pairing.FaceCost
public import Pairing.TimeBin
import Mathlib.Tactic.Positivity

/-! # Each disagreement with a nearby clock value needs an endpoint of a hop -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

open AH.Census.Group
variable {b : Bin n} {z : State J n} {R : Tape n J} {x y : Bits J} {r u v : ℝ}

def stamps (b : Bin n) (R : Tape n J) (x : Bits J) :=
  ∀ j, ∃ k, b.marks R j k (x j)

def flipped (z : State J n) (i : Coord n) :=
  univ.filter fun j => (z (i-1)).1 j ≠ (z i).1 j

def misses (x y : Bits J) := univ.filter fun j => x j ≠ y j

variable {e}

omit [Fintype I] [Fintype X] in
theorem two_sites (h : legal e δ S z R) {i : Coord n} (hi : i ∈ S) :
    (flipped z i).card ≤ 2 := by
  rcases (h i hi).1 with hh|⟨s,q,hq⟩
  · simp [flipped,hh]
  have hs : (flipped z i).image e ⊆ {AH.dst δ q,AH.src δ q} := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hn := (mem_filter.mp hj).2
    by_contra hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    obtain ⟨h₁,h₂⟩ := selected hq j
    cases s
    · apply hn
      apply bit_eq
      exact sub_eq_zero.mp (by simpa [Wire.pin,Ne.symm hp.1,Ne.symm hp.2,layer] using h₁)
    exact hn h₂
  rw [← card_image_of_injective _ e.injective]
  exact (card_le_card hs).trans ((card_insert_le ..).trans (by simp))

omit [Fintype I] [Fintype X] in
theorem discrepancies (h : legal e δ b.indices z R) (hx : stamps b R x) :
    (misses x (z (b.cut 0)).1).card ≤ 2 * number b.indices z := by
  let W := b.indices.filter fun i => z (i-1) ≠ z i
  have hs : misses x (z (b.cut 0)).1 ⊆ W.biUnion (flipped z) := by
    intro j hj
    obtain ⟨l,hl⟩ := hx j
    by_contra hh
    apply (mem_filter.mp hj).2
    have hp := (b.reads z false h Subset.rfl hl).1
    refine hp.symm.trans (b.constant_between id j z false
      (Nat.zero_le l) hl.1.le ?_ rfl).symm
    intro k _ hk he
    obtain ⟨hk',he'⟩ := mem_filter.mp he
    have hn : (z (b.slot k-1)).1 j ≠ (z (b.slot k)).1 j :=
      fun hj => he' (fun _ hv => by subst_vars; exact hj)
    exact hh (mem_biUnion.mpr ⟨b.slot k,mem_filter.mpr ⟨hk',fun eq => hn (by rw [eq])⟩,
      mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
  apply (card_le_card hs).trans ((card_biUnion_le ..).trans ?_)
  refine (sum_le_sum (g := fun _ => 2) (fun i hi => two_sites h (mem_filter.mp hi).1)).trans_eq ?_
  rw [sum_const,smul_eq_mul,mul_comm]; rfl

end AH.Census.Face
