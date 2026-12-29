module

public import Pairing.ShadowLaw
public import Pairing.SentryTail

/-! # Identifying the lengths paid for distinct hidden portions of the boundary -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Records Spectral Filter Topology Panel

variable {X I C : Type} [AddCommGroup X] [Fintype I] {δ : I → X} {n l m k : ℕ}
  {g : Grid δ (side l)} {Ω : Finset (Bond m X)}
  {V : Finset (Label m X)} {D : C → Finset (Label m X)} {r : C → ℕ}

def fog (g : Grid δ (side l)) (Ω : Finset (Bond m X)) (V : Finset (Label m X)) (r : ℕ) :=
  ∃ p ∈ Ω, hits (length g) V p ∧ span (length g) p + 1 = r

def spaced (g : Grid δ (side l)) (D : C → Finset (Label m X)) (r : C → ℕ) :=
  ∀ c b, c ≠ b → ∀ x ∈ D c, ∀ y ∈ D b, 9*(r c+r b) < length g x y

theorem fog_iff :
    (∃ x ∈ V, hidden g Ω x) ↔ ∃ r, 0 < r ∧ fog g Ω V r := by
  constructor
  · rintro ⟨x,hx,p,hp,he⟩
    exact ⟨_,Nat.succ_pos _,p,hp,⟨x,hx,he⟩,rfl⟩
  rintro ⟨_,_,p,hp,⟨x,hx,he⟩,_⟩
  exact ⟨x,hx,p,hp,he⟩

variable [Fintype C]

theorem fog_sum (hs : spaced g D r) (hf : ∀ c, fog g Ω (D c) (r c)) :
    ∑ c, r c ≤ ∑ p ∈ Ω, breadth (length g) (univ.biUnion D) p := by
  choose p hp hg using hf
  have hi : Function.Injective p := by
    intro c b he
    by_contra hn
    obtain ⟨⟨x,hx,hx'⟩,hc⟩ := hg c
    obtain ⟨⟨y,hy,hy'⟩,hb⟩ := hg b
    have hh := length_triangle g x (p c).1 y
    rw [he,length_swap g (p b).1 y] at hh
    rw [he] at hx'
    rw [he] at hc
    have := hs c b hn x hx y hy
    omega
  let f := breadth (length g) (univ.biUnion D)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show univ.image p ⊆ Ω from image_subset_iff.mpr fun c _ => hp c)
    (f := f) fun _ _ _ => Nat.zero_le _)
  rw [sum_image hi.injOn]
  apply sum_le_sum
  intro c _
  obtain ⟨⟨x,hx,hx'⟩,hc⟩ := hg c
  have hn : hits (length g) (univ.biUnion D) (p c) :=
    ⟨x,mem_biUnion.mpr ⟨c,mem_univ _,hx⟩,hx'⟩
  unfold f
  rw [breadth,ite_eq_left hn,hc]

end AH.Sweep.Beacon
