module

public import Pairing.RideTrace

/-! # Every live tile enclosed in the slab crosses its middle section -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

variable (g : Tiled R L A)
include g

theorem seedAt.present (hi : seedAt A v x i) : onSpan R v x := by
  obtain ⟨h,⟨s,hs⟩,he⟩ := hi
  have hv := g.valid i
  rw [across,hs] at h
  rw [hs] at hv he
  exact ⟨s,hv,he,h⟩

theorem enclosed.change (h : enclosed A u w Z i) (ht : sameRide A i j) : enclosed A u w Z j :=
  fun k hk => h k (sameRide.trans g ht hk)

variable [Fintype σ] (hp : Progress A) (hf : filled L A u w Z)
    (hi : (A i).live = true) (h : enclosed A u w Z i) (hd : during A u w i)
include hp hf hi h hd

theorem enclosed.cross (hl : u ≤ v) (hr : v ≤ w) (hv : R v = none) :
    ∃ j, sameRide A i j ∧ across A j v := by
  rcases le_or_gt (A i).enters.1 v with ht|ht
  · have hf' : filled L A u v Z := fun _ _ hl' hr' => hf _ _ hl' (hr'.trans hr)
    have he : enclosed A u v Z i :=
      fun j hj hk => h j hj ⟨hk.1.trans hr,hk.2⟩
    obtain ⟨j,hj,hk,_⟩ := enclosed.late g hp hf' hi he ⟨ht,hd.2⟩ hv
    exact ⟨j,hj,hk⟩
  have hf' : filled L A v w Z := fun _ _ hl' hr' => hf _ _ (hl.trans_lt hl') hr'
  have he : enclosed A v w Z i :=
    fun j hj hk => h j hj ⟨hk.1,hl.trans_lt hk.2⟩
  obtain ⟨j,hj,hk,_⟩ := enclosed.early g hp hf' hi he ⟨hd.1,ht.trans (hp i)⟩
  exact ⟨j,hj,hk⟩

theorem enclosed.observe (hl : u ≤ v) (hr : v ≤ w) (hv : R v = none) (hs : stillAt A v) :
    ∃ x ∈ Z, onSpan R v x ∧ (∀ j, seedAt A v x j → enclosed A u w Z j) ∧
      ∃ j, seedAt A v x j ∧ sameRide A i j := by
  obtain ⟨j,hj,hv'⟩ := enclosed.cross g hp hf hi h hd hl hr hv
  have hj' := (sameRide.mark g hj).symm.trans hi
  have ho : seedAt A v (A j).enters.2 j := ⟨hv',hs _ hj' hv',rfl⟩
  have hz := (h _ hj ⟨hv'.1.trans hr,hl.trans_lt hv'.2⟩).1
  refine ⟨_,hz,seedAt.present g ho,?_,j,ho,hj⟩
  intro k hk
  obtain rfl := seedAt.only g ho hk
  exact enclosed.change g h hj

end AH.Wick.Clock
