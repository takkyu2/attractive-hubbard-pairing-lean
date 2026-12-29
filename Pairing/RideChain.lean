module

public import Pairing.RideOrder

/-! # Writing a finite piece of an occupied component as a linked row -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation

variable {X σ κ : Type} {n : ℕ} {R : Pins n X} {L : SqR (Grid n X)}
  {A : σ → Placed n X} {i j k : σ} {v u w : Fin (n+1)} {x : X} {Z : Finset X}

def RideRow (A : σ → Placed n X) {m : ℕ} (f : Fin (m+1) → σ) :=
  ∀ a : Fin m, link A (f a.castSucc) (f a.succ)

variable {m : ℕ} {f : Fin (m+1) → σ}

theorem RideRow.snoc (h : RideRow A f) (he : link A (f (Fin.last m)) j) :
    ∃ t : Fin (m+2) → σ, RideRow A t ∧ t 0 = f 0 ∧ t (Fin.last (m+1)) = j := by
  let t : Fin (m+2) → σ := Fin.lastCases j f
  have ht (a : Fin (m+1)) : t a.castSucc = f a := by simp [t]
  have ht' : t (Fin.last (m+1)) = j := by simp [t]
  refine ⟨t,?_,ht 0,ht'⟩
  intro a
  rw [ht]
  refine Fin.lastCases ?_ (fun b => ?_) a
  · rw [Fin.succ_last,ht']
    exact he
  rw [← Fin.castSucc_succ,ht]
  exact h b

theorem RideRow.prefix (h : RideRow A f) (a : Fin (m+1)) : Ride A (f 0) (f a) := by
  induction a using Fin.induction with
  | zero => exact .refl
  | succ a ih => exact ih.tail (h a)

theorem RideRow.suffix (h : RideRow A f) (a : Fin (m+1)) : Ride A (f a) (f (Fin.last m)) := by
  induction a using Fin.reverseInduction with
  | last => exact .refl
  | cast a ih => exact ReflTransGen.head (h a) ih

theorem Ride.row_of (h : Ride A i j) :
    ∃ (m : ℕ) (f : Fin (m+1) → σ), RideRow A f ∧ f 0 = i ∧ f (Fin.last m) = j := by
  induction h with
  | refl => exact ⟨0,fun _ => i,fun a => Fin.elim0 a,rfl,rfl⟩
  | @tail b c _ hl ih =>
    obtain ⟨m,f,hr,he,rfl⟩ := ih
    obtain ⟨t,ht,ht₀,ht'⟩ := hr.snoc hl
    exact ⟨m+1,t,ht,ht₀.trans he,ht'⟩

theorem Ride.row_long (h : Ride A i j) (hn : i ≠ j) :
    ∃ (m : ℕ) (f : Fin (m+2) → σ), RideRow A f ∧ f 0 = i ∧ f (Fin.last (m+1)) = j := by
  obtain ⟨m,f,hr,he,he'⟩ := Ride.row_of h
  cases m with
  | zero => exact (hn (he.symm.trans he')).elim
  | succ m => exact ⟨m,f,hr,he,he'⟩

end AH.Wick.Clock
