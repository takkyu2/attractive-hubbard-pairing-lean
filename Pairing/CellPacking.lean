module

public import Pairing.FractionalCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fractional weights on overlapping translates by greedy thinning -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Swarm
open Spectral Cell GibbsTrace

variable {X I : Type} [AddCommGroup X] {δ : I → X} {n w : ℕ} {g : Grid δ n}
  {S : Finset X} {d : X → ℝ}

def clash (g : Grid δ n) (w : ℕ) (z y : X) : Prop :=
  z = y ∨ ∃ x, Covers g w z x ∧ Covers g w y x

theorem greedy (hd : ∀ z ∈ S, 0 ≤ d z)
    (hc : ∀ z ∈ S, ∑ y ∈ S.filter (clash g w z), d y ≤ 1) :
    Admits (Separate g w) S d := by
  intro v
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨z,hz,hm⟩ := exists_max_image S v h
      by_cases hp : 0 ≤ v z
      · let P := clash g w z
        let T := S.filter fun y => ¬ P y
        have hn : z ∉ T := fun e => (mem_filter.mp e).2 (Or.inl rfl)
        have ht : T ⊂ S := ⟨filter_subset ..,fun hh => hn (hh hz)⟩
        obtain ⟨C,hC,hsep,hw⟩ := ih T ht (fun y hy => hd y (ht.1 hy)) (fun y hy =>
          (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ht.1)
            (fun x hx _ => hd _ (mem_filter.mp hx).1)).trans (hc y (ht.1 hy)))
        refine ⟨insert z C,insert_subset hz (hC.trans ht.1),?_,?_⟩
        · intro a ha b hb x hx hy
          rcases mem_insert.mp ha with ea|ha' <;> rcases mem_insert.mp hb with eb|hb'
          · exact ea.trans eb.symm
          · subst a
            exact ((mem_filter.mp (hC hb')).2 (Or.inr ⟨x,hx,hy⟩)).elim
          · subst b
            exact ((mem_filter.mp (hC ha')).2 (Or.inr ⟨x,hy,hx⟩)).elim
          exact hsep a ha' b hb' x hx hy
        rw [sum_insert (fun e => hn (hC e)),← sum_filter_add_sum_filter_not S P]
        refine add_le_add ?_ hw
        apply le_trans _ (mul_le_of_le_one_left hp (hc z hz))
        rw [Finset.sum_mul]
        exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
          (hm _ (mem_filter.mp hy).1) (hd _ (mem_filter.mp hy).1)
      refine ⟨∅,empty_subset _,by simp [Separate],?_⟩
      rw [sum_empty]
      exact sum_nonpos fun y hy => mul_nonpos_of_nonneg_of_nonpos (hd y hy)
        ((hm y hy).trans (le_of_not_ge hp))
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨∅,Subset.rfl,by simp [Separate],by simp⟩

variable [Fintype X] [Fintype I] [NeZero w]

theorem observed_sum (hw : 4*w ≤ n) (i : Fock X) (d : X → ℝ) (S : Finset X) :
    ∑ z ∈ S, d z * observed g w i z =
      ∑ x, (∑ z ∈ S, if Covers g w z x then d z else 0) * measured i x := by
  simp only [Finset.sum_mul]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro z _
  have h := mask_sum g hw {z} (measured i)
  rw [sum_singleton] at h
  rw [observed,← h,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [mask,sum_singleton]
  split <;> simp

end AH.Swarm
