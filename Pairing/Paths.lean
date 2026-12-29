module

public import Pairing.Strand

/-! # Ordered paths between two cuts in a tiling -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)} {A : σ → Placed n X}
  {E : Finset σ} {l r : κ → σ}

variable {u : Fin (n+1)} {m : κ → ℕ} {v : ∀ i, Fin (m i+2) → σ}


/-- A trajectory contains a quiet tile crossing the early section, zero or
more intermediate tiles, and a final quiet tile. -/
structure Paths (A : σ → Placed n X) (u : Fin (n+1)) (m : κ → ℕ)
    (v : ∀ i, Fin (m i+2) → σ) : Prop where
  live : ∀ i a, (A (v i a)).live = true
  positive : ∀ i a, (A (v i a)).enters.1 < (A (v i a)).leaves.1
  link : ∀ i (a : Fin (m i+1)), (A (v i a.castSucc)).leaves = (A (v i a.succ)).enters
  first : ∀ i, ∃ s, A (v i 0) = .quiet s true ∧ s.lo ≤ u ∧ u < s.hi
  last : ∀ i, ∃ s, A (v i (Fin.last (m i+1))) = .quiet s true
  separate : Function.Injective (fun i => v i 0)

namespace Paths

def start (v : ∀ i, Fin (m i+2) → σ) (i : κ) := v i 0
def finish (v : ∀ i, Fin (m i+2) → σ) (i : κ) := v i (Fin.last (m i+1))

abbrev Slots (m : κ → ℕ) := Σ i, Fin (m i+2)

def atSlot (v : ∀ i, Fin (m i+2) → σ) (p : Slots m) := v p.1 p.2

variable (p : Paths A u m v) (g : Tiled R L A)
include p

theorem left (j : κ) : (A (start v j)).enters.1 ≤ u := by
  obtain ⟨s,hs,h,_⟩ := p.first j
  rw [start,hs]
  exact h

theorem after (j : κ) (a : Fin (m j+2)) : u < (A (v j a)).leaves.1 := by
  induction a using Fin.induction with
  | zero =>
    obtain ⟨s,hs,_,h⟩ := p.first j
    rw [hs]
    exact h
  | succ a ih =>
    rw [p.link] at ih
    exact ih.trans (p.positive _ _)

theorem internal (i : κ) (a : Fin (m i+1)) : v i a.succ ∉ Set.range (start v) := by
  rintro ⟨j,hj⟩
  have ha := p.after i a.castSucc
  rw [p.link,← hj] at ha
  exact not_lt_of_ge (p.left j) ha

include g

theorem shared (i : κ) (a : Fin (m i+2)) (j : κ) (b : Fin (m j+2)) (he : v i a = v j b) :
    i = j ∧ a.val = b.val := by
  induction a using Fin.induction generalizing b with
  | zero =>
    revert he
    refine Fin.cases (fun h => ⟨p.separate h,rfl⟩)
      (fun k h => (p.internal j k ⟨i,h⟩).elim) b
  | succ a ih =>
    revert he
    refine Fin.cases (fun h => (p.internal i a ⟨j,h.symm⟩).elim) (fun k h => ?_) b
    have hh : v i a.castSucc = v j k.castSucc := by
      apply g.leaves_inj
      exact (p.link i a).trans ((congrArg (fun z => (A z).enters) h).trans (p.link j k).symm)
    obtain ⟨h₁,h₂⟩ := ih k.castSucc hh
    exact ⟨h₁,congrArg Nat.succ h₂⟩

theorem slots : Function.Injective (atSlot v) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  obtain ⟨rfl,h⟩ := p.shared g i a j b he
  rw [Fin.ext h]

theorem last_inj : Function.Injective (finish v) := by
  intro i j he
  exact (p.shared g i (Fin.last _) j (Fin.last _) he).1

theorem before_end (i : κ) (a : Fin (m i+1)) : v i a.castSucc ∉ Set.range (finish v) := by
  rintro ⟨j,hj⟩
  obtain ⟨rfl,he⟩ := p.shared g i a.castSucc j (Fin.last _) hj.symm
  simp at he
  omega

variable [Fintype κ]

def used (v : ∀ i, Fin (m i+2) → σ) := univ.image (atSlot v)

omit p g in
theorem uses (i : κ) (a : Fin (m i+2)) : v i a ∈ used v :=
  mem_image.mpr ⟨⟨i,a⟩,mem_univ _,rfl⟩

theorem strands : Strands A (used v) (start v) (finish v) := by
  refine ⟨?_,?_,fun i => ⟨uses _ _,p.last i⟩,p.separate,p.last_inj g,?_,?_⟩
  · intro i hi
    obtain ⟨⟨j,a⟩,_,rfl⟩ := mem_image.mp hi
    exact p.live j a
  · intro i
    obtain ⟨s,hs,_⟩ := p.first i
    exact ⟨uses _ _,s,hs⟩
  · exact fun i j h => p.before_end g i 0 ⟨j,h.symm⟩
  intro z
  constructor
  · rintro ⟨i,hi,hn,rfl⟩
    obtain ⟨⟨j,a⟩,_,rfl⟩ := mem_image.mp hi
    change v j a ∉ Set.range (finish v) at hn
    change ∃ i ∈ used v, i ∉ Set.range (start v) ∧ (A i).enters = (A (v j a)).leaves
    revert hn
    refine Fin.lastCases (fun h => (h ⟨j,rfl⟩).elim) (fun k _ => ?_) a
    exact ⟨_,uses j k.succ,p.internal j k,(p.link j k).symm⟩
  rintro ⟨i,hi,hn,rfl⟩
  obtain ⟨⟨j,a⟩,_,rfl⟩ := mem_image.mp hi
  change v j a ∉ Set.range (start v) at hn
  change ∃ i ∈ used v, i ∉ Set.range (finish v) ∧ (A i).leaves = (A (v j a)).enters
  revert hn
  refine Fin.cases (fun h => (h ⟨j,rfl⟩).elim) (fun k _ => ?_) a
  exact ⟨_,uses j k.castSucc,p.before_end g j k,p.link j k⟩

end Paths
end AH.Wick.Clock
