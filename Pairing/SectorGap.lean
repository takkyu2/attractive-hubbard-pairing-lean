module

public import Pairing.Chance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Missing and premature pins in a regional trial -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {J C : Type} [Fintype J] (F : J → C) (c : C)
  {n : ℕ} (S : Finset (Coord n)) {x : ℝ} (z : State J n)

def present (j : J) (q : Mark J) := q.map Prod.fst = some j

omit [Fintype J] in
theorem present_iff (j : J) (q : Mark J) :
    present j q ↔ ∃ v, q = some (j,v) := by
  rcases q with _|⟨k,b⟩ <;> simp [present,eq_comm]

theorem box_chance (hx : 0 ≤ x) (T : Finset (Coord n)) (P : Coord n → Mark J → Prop) :
    chance (trialLaw F c S z x) (fun R => ∀ i ∈ T, P i (R i)) =
    ∏ i ∈ T, chance (unit F c (z (i-1)) (rate S x i)) (P i) := by
  let G (i : Coord n) (p : Mark J) :=
    if i ∈ T → P i p then unit F c (z (i-1)) (rate S x i) p else 0
  have he (R : Tape n J) : (if ∀ i ∈ T, P i (R i) then trialLaw F c S z x R else 0) =
      ∏ i, G i (R i) := by
    split
    · rename_i h
      exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
    rename_i h
    push Not at h
    obtain ⟨i,hi,hg⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [G,hi,hg])).symm
  rw [chance]
  trans ∑ R : Tape n J, ∏ i, G i (R i)
  · refine sum_congr rfl fun R _ => ?_
    rw [← he]
    split_ifs <;> rfl
  rw [← Fintype.prod_sum,← prod_subset (subset_univ T)]
  · exact prod_congr rfl fun i hi => by simp [G,hi,chance]
  intro i _ hi
  simp only [G,hi,false_implies,ite_true,unit_one _ _ _ (rate_nn S hx _)]

variable {F c} {j : J}

theorem present_chance (w : Fock J) (x : ℝ) (hj : F j = c) :
    chance (unit F c w x) (present j) = x / (1+x*(sites F c).card) := by
  have he := unit_sum F c w x (fun y => if y = some j then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,Option.some.injEq,reduceCtorEq,
    ite_false,zero_add,sum_ite_eq',show j ∈ sites F c from mem_filter.mpr ⟨mem_univ _,hj⟩,ite_true] at he
  rw [← he,chance]
  exact sum_congr rfl fun q _ => by unfold present; split_ifs <;> rfl

theorem absent_chance (w : Fock J) (hx : 0 ≤ x) (hc : x*(sites F c).card ≤ 1)
    (hj : F j = c) :
    chance (unit F c w x) (fun q => ¬ present j q) ≤ Real.exp (-(x/2)) := by
  have he : chance (unit F c w x) (present j) +
      chance (unit F c w x) (fun q => ¬ present j q) = 1 := by
    rw [chance,chance,← sum_add_distrib,← unit_one F c w hx]
    exact sum_congr rfl fun i _ => by by_cases hi : present j i <;> simp [hi]
  rw [present_chance w x hj] at he
  apply le_trans _ (Real.add_one_le_exp _)
  have hh : x/2 ≤ x / (1+x*(sites F c).card) :=
    div_le_div_of_nonneg_left hx (by positivity) (by linarith only [hc])
  linarith only [hh,he]

theorem misses (hx : 0 ≤ x) (hc : x*(sites F c).card ≤ 1) (hj : F j = c)
    {T : Finset (Coord n)} (ht : T ⊆ S) :
    chance (trialLaw F c S z x) (fun R => ∀ i ∈ T, ¬present j (R i)) ≤
      Real.exp (-(x*T.card/2)) := by
  rw [box_chance F c S z hx T (fun _ q => ¬ present j q)]
  apply (prod_le_prod₀ (g := fun _ => Real.exp (-(x/2))) (fun i _ => chance_nn (unit_nn _ _ _ (rate_nn S hx i)) _)
    (fun i hi => by rw [rate,ite_eq_left (ht hi)]; exact absent_chance (z (i-1)) hx hc hj)).trans
  rw [prod_const,← Real.exp_nat_mul]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem rings (hx : 0 ≤ x) (hj : F j = c) (i : Coord n) :
    chance (trialLaw F c S z x) (fun R => present j (R i)) ≤ x := by
  have he := box_chance F c S z hx {i} (fun _ q => present j q)
  simp only [prod_singleton,mem_singleton,forall_eq,present_chance _ _ hj] at he
  rw [he]
  apply (div_le_self (rate_nn S hx i) (le_add_of_nonneg_right
    (mul_nonneg (rate_nn S hx i) (Nat.cast_nonneg _)))).trans
  unfold rate
  split <;> first | exact le_rfl | exact hx

end AH.Census.Group
