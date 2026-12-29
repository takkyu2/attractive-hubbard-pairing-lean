module

public import Pairing.Trigger

/-! # Greedy packing by directed pairs, ordered by decreasing length -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon

variable {Ω : Type} {d : Ω → Ω → ℕ} {S C : Finset (Ω × Ω)} {p q : Ω × Ω}

def span (d : Ω → Ω → ℕ) (p : Ω × Ω) := d p.1 p.2
def radius (d : Ω → Ω → ℕ) (p : Ω × Ω) := 8 * span d p + 8

structure Geometry (d : Ω → Ω → ℕ) : Prop where
  self : ∀ u, d u u = 0
  swap : ∀ u v, d u v = d v u
  tri : ∀ u v w, d u w ≤ d u v + d v w

structure Packing (d : Ω → Ω → ℕ) (S C : Finset (Ω × Ω)) : Prop where
  subset : C ⊆ S
  apart : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → radius d p < d p.1 q.1
  covers : ∀ p ∈ S, ∃ q ∈ C, span d p ≤ span d q ∧ d p.1 q.1 ≤ radius d q

variable (g : Geometry d)
include g

theorem Geometry.pack (S : Finset (Ω × Ω)) : ∃ C, Packing d S C := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨p,hp,hmax⟩ := exists_max_image S (span d) h
      let T := S.filter fun q => radius d p < d q.1 p.1
      have hn : p ∉ T := by simp [T,g.self]
      have he : T ⊂ S := ⟨filter_subset ..,fun hs => hn (hs hp)⟩
      obtain ⟨C,hC⟩ := ih T he
      have hs (x) (hx : x ∈ C) := (mem_filter.mp (hC.subset hx))
      refine ⟨insert p C,⟨insert_subset hp (hC.subset.trans he.1),?_,?_⟩⟩
      · intro u hu v hv huv
        rcases mem_insert.mp hu with eu|hu' <;> rcases mem_insert.mp hv with ev|hv'
        · exact (huv (eu.trans ev.symm)).elim
        · rw [eu,g.swap]
          exact (hs v hv').2
        · rw [ev]
          exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hmax u (hs u hu').1)) _)
            (hs u hu').2
        exact hC.apart u hu' v hv' huv
      intro u hu
      by_cases e : radius d p < d u.1 p.1
      · obtain ⟨q,hq,h₁,h₂⟩ := hC.covers u (mem_filter.mpr ⟨hu,e⟩)
        exact ⟨q,mem_insert_of_mem hq,h₁,h₂⟩
      exact ⟨p,mem_insert_self ..,hmax u hu,le_of_not_gt e⟩
    exact ⟨∅,empty_subset _,by simp,fun _ hp => (h ⟨_,hp⟩).elim⟩

variable (f : Packing d S C)
include f

theorem Packing.maximal (hp : p ∈ C) {v : Ω} (hv : (p.1,v) ∈ S) :
    d p.1 v ≤ span d p := by
  obtain ⟨q,hq,hu,hd⟩ := f.covers _ hv
  by_cases e : q = p
  · subst q; exact hu
  exact ((f.apart q hq p hp e).not_ge ((g.swap q.1 p.1).le.trans hd)).elim

theorem Packing.distances (hp : p ∈ C) (hq : q ∈ C) (hn : p ≠ q) :
    4*span d p + 4 ≤ d p.1 q.2 := by
  have h₁ := f.apart p hp q hq hn
  have h₂ := f.apart q hq p hp hn.symm
  rw [g.swap q.1 p.1] at h₂
  have h₃ := g.tri p.1 q.2 q.1
  rw [g.swap q.2 q.1] at h₃
  unfold radius span at *
  omega

theorem Packing.excludes (hp : p ∈ C) (hq : q ∈ C) (hn : p ≠ q) :
    (p.1,q.2) ∉ S := by
  intro hm
  have := f.maximal g hp hm
  have := f.distances g hp hq hn
  omega

theorem Packing.ends (hp : p ∈ C) (hq : q ∈ C) (he : p.2 = q.2) : p = q := by
  by_contra hn
  have hv := f.distances g hp hq hn
  rw [← he] at hv
  unfold span at hv
  omega

theorem Packing.encloses (hp : p ∈ S) :
    ∃ q ∈ C, span d p ≤ span d q ∧ d p.1 q.1 ≤ radius d q ∧
      d p.2 q.1 ≤ 9 * (span d q + 1) := by
  obtain ⟨q,hq,h₁,h₂⟩ := f.covers p hp
  refine ⟨q,hq,h₁,h₂,?_⟩
  have hv := g.tri p.2 p.1 q.1
  rw [g.swap p.2 p.1] at hv
  unfold radius span at *
  omega

end AH.Sweep.Beacon
