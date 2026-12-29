module

public import Pairing.RideEnds
public import Pairing.RideChain

/-! # Ordered enumeration between sections, including a prescribed interior tile -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

def cutsApart (A : σ → Placed n X) (u w : Fin (n+1)) :=
  ∀ i, across A i u → ¬ across A i w

def stillAt (A : σ → Placed n X) (u : Fin (n+1)) :=
  ∀ i, (A i).live = true → across A i u → ∃ s, A i = .quiet s true

structure TraceTo (A : σ → Placed n X) (u w : Fin (n+1)) (Z : Finset X) (i : σ)
    (m : ℕ) (f : Fin (m+2) → σ) : Prop where
  row : RideRow A f
  starts : across A (f 0) u
  ends : across A (f (Fin.last (m+1))) w
  contains : ∃ a, f a = i
  live : ∀ a, (A (f a)).live = true
  stays : ∀ a, (A (f a)).enters.2 ∈ Z ∧ (A (f a)).leaves.2 ∈ Z

theorem RideRow.complete {m : ℕ} {f : Fin (m+1) → σ} (hr : RideRow A f)
    (hg : Tiled R L A) (hp : Progress A) (ha : Ride A (f 0) i) (hb : Ride A i (f (Fin.last m))) :
    ∃ a, f a = i := by
  induction m with
  | zero =>
    have e : f (Fin.last 0) = f 0 := rfl
    rw [e] at hb
    refine ⟨0,?_⟩
    rcases Ride.order ha hp with e|e
    · exact e
    rcases Ride.order hb hp with e'|e'
    · exact e'.symm
    exact ((hp i).not_ge (e'.trans ((hp _).le.trans e))).elim
  | succ m ih =>
    by_cases he : f (Fin.last (m+1)) = i
    · exact ⟨_,he⟩
    obtain ⟨j,hj,hj'⟩ := hb.cases_tail.resolve_left he
    have e : f (Fin.last m).castSucc = j := by
      have ht := hr (Fin.last m)
      rw [Fin.succ_last] at ht
      exact hg.leaves_inj (Eq.trans ht (Eq.symm hj'))
    have hr' : RideRow A (fun a : Fin (m+1) => f a.castSucc) :=
      fun a => hr a.castSucc
    rw [← e] at hj
    obtain ⟨a,ha⟩ := ih hr' ha hj
    exact ⟨a.castSucc,ha⟩

variable [Fintype σ]
  (g : Tiled R L A) (hp : Progress A) (hf : filled L A u w Z)
  (hi : (A i).live = true) (h : enclosed A u w Z i) (hd : during A u w i)

include g hp hf hi h hd

theorem enclosed.trace (hw : R w = none) (hn : cutsApart A u w) :
    ∃ (m : ℕ) (f : Fin (m+2) → σ), TraceTo A u w Z i m f := by
  obtain ⟨j,hj,hu,ha⟩ := enclosed.early g hp hf hi h hd
  obtain ⟨k,_,hv,hb⟩ := enclosed.late g hp hf hi h hd hw
  have hne : j ≠ k := fun e => hn k (e ▸ hu) hv
  obtain ⟨m,f,hr,rfl,rfl⟩ := Ride.row_long (ha.trans hb) hne
  have hh (a) : sameRide A i (f a) :=
    sameRide.trans g hj (.inl (hr.prefix a))
  refine ⟨m,f,hr,hu,hv,hr.complete g hp ha hb,fun a => (sameRide.mark g (hh a)).symm.trans hi,?_⟩
  intro a
  apply h _ (hh a)
  constructor
  · rcases Ride.order (hr.suffix a) hp with e|e
    · rw [e]; exact hv.1
    exact (hp _).le.trans (e.trans hv.1)
  rcases Ride.order (hr.prefix a) hp with e|e
  · rw [← e]; exact hu.2
  exact hu.2.trans_le (e.trans (hp _).le)

end AH.Wick.Clock
