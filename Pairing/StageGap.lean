module

public import Pairing.MarkedCost
public import Pairing.Chance
public import Pairing.TimeRange

/-! # A full interval of free stages next to every active gate -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Sweep.Beacon
open GibbsTrace Records Census.Group

variable {X : Type} {m n k d : ℕ} {z : Coord m} {T : Record X (side n)}

def front (n k d : ℕ) (z : Coord m) :=
  (band n k z).filter fun v => v.val < z.val*k+2*d

def rear (n k d : ℕ) (z : Coord m) :=
  (band n k z).filter fun v => z.val*k+k ≤ v.val+2*d

def following (d : ℕ) (v : Fin (side n)) :=
  univ.filter fun w : Fin (side n) => v.val < w.val ∧ w.val ≤ v.val+2*d

theorem front_size : (front n k d z).card ≤ 2*d := by
  refine le_trans (card_le_card_of_injOn (fun v : Fin (side n) => v.val-z.val*k)
    (t := range (2*d)) ?_ ?_) (card_range _).le
  · intro v hv
    exact mem_range.mpr (Nat.sub_lt_right_of_lt_add
      (mem_filter.mp (mem_filter.mp hv).1).2.1 (by rw [add_comm]; exact (mem_filter.mp hv).2))
  intro i hi j hj he
  have h₁ := (mem_filter.mp (mem_filter.mp hi).1).2.1
  have h₂ := (mem_filter.mp (mem_filter.mp hj).1).2.1
  exact Fin.ext (by change i.val - z.val*k = j.val - z.val*k at he; omega)

theorem rear_size : (rear n k d z).card ≤ 2*d := by
  refine le_trans (card_le_card_of_injOn (fun v : Fin (side n) => z.val*k+k-1-v.val)
    (t := range (2*d)) ?_ ?_) (card_range _).le
  · intro v hv
    have h := (mem_filter.mp hv).2
    have h' := (mem_filter.mp (mem_filter.mp hv).1).2.2
    exact mem_range.mpr (by change z.val*k+k-1-v.val < 2*d; omega)
  intro i hi j hj he
  have h₁ := (mem_filter.mp (mem_filter.mp hi).1).2.2
  have h₂ := (mem_filter.mp (mem_filter.mp hj).1).2.2
  exact Fin.ext (by change z.val*k+k-1-i.val = z.val*k+k-1-j.val at he; omega)

theorem following_size (v : Fin (side n)) : (following d v).card ≤ 2*d := by
  refine le_trans (card_le_card_of_injOn (fun w : Fin (side n) => w.val-v.val-1)
    (t := range (2*d)) ?_ ?_) (card_range _).le
  · intro w hw
    obtain ⟨h,h'⟩ := (mem_filter.mp hw).2
    exact mem_range.mpr (by change w.val-v.val-1 < 2*d; omega)
  intro i hi j hj he
  have h₁ := (mem_filter.mp hi).2.1
  have h₂ := (mem_filter.mp hj).2.1
  exact Fin.ext (by change i.val-v.val-1 = j.val-v.val-1 at he; omega)

def cramped (k d : ℕ) (z : Coord m) (T : Record X (side n)) :=
  (∃ v ∈ front n k d z ∪ rear n k d z, T v ≠ none) ∨
  ∃ v ∈ band n k z, ∃ w ∈ following d v, T v ≠ none ∧ T w ≠ none

theorem elbow (he : side n = side m*k) (hd : 2*d < k) (h : ¬cramped k d z T)
    {v : Fin (side n)} (hv : v ∈ band n k z) (hf : T v = none) :
    ∃ a b : Fin (side n), a ≤ v ∧ v ≤ b ∧ a.val+d = b.val ∧
      ∀ j, a ≤ j → j ≤ b → j ∈ band n k z ∧ T j = none := by
  obtain ⟨hl,hr⟩ := (mem_filter.mp hv).2
  have hz : z.val*k + k ≤ side n := by
    rw [he,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ z.val_lt
  by_cases hh : v.val+d < z.val*k+k ∧
      ∀ j : Fin (side n), v ≤ j → j.val ≤ v.val+d → T j = none
  · refine ⟨v,⟨v.val+d,by omega⟩,le_rfl,by exact Nat.le_add_right _ _,rfl,?_⟩
    intro j hj hj'
    change j.val ≤ v.val+d at hj'
    exact ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,hh.2 j hj hj'⟩
  have hh' : z.val*k+d ≤ v.val ∧
      ∀ j : Fin (side n), v.val ≤ j.val+d → j ≤ v → T j = none := by
    by_contra! hm
    by_cases hb : v.val+d < z.val*k+k
    · obtain ⟨j,hj,hj',hmj⟩ := not_forall.mp (fun a => hh ⟨hb,a⟩) |>.imp fun _ hj =>
        not_imp.mp hj |>.imp_right fun b => not_imp.mp b
      by_cases ha : z.val*k+d ≤ v.val
      · obtain ⟨i,hi,hi',hmi⟩ := hm ha
        have hij : i.val < j.val := by
          by_contra! h'
          exact hmi ((congrArg T (show i = v by omega)).trans hf)
        exact h (.inr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,j,
          mem_filter.mpr ⟨mem_univ _,by omega⟩,hmi,hmj⟩)
      exact h (.inl ⟨j,mem_union.mpr (.inl (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,by omega⟩)),hmj⟩)
    obtain ⟨i,hi,hi',hmi⟩ := hm (by omega)
    exact h (.inl ⟨i,mem_union.mpr (.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,by omega⟩)),hmi⟩)
  let a : Fin (side n) := ⟨v.val-d,by omega⟩
  have ha : a.val = v.val-d := rfl
  refine ⟨a,v,by omega,le_rfl,by omega,fun j hj hj' => ?_⟩
  exact ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,hh'.2 j (by omega) hj'⟩

end AH.Sweep.Beacon
