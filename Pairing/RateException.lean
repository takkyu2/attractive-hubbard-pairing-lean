module

public import Pairing.TrialTail
public import Pairing.BinFamily
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A single test for all pair rates in all bins of a region -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {B J C : Type} [Fintype J] [Fintype B] (F : J → C) (c : C)
  (D : B → Bin n) {S : Finset (Coord n)} (z : State J n) {M : ℕ}

def irregular (x η : ℝ) (R : Tape n J) :=
  ∃ b ∈ univ, ∃ j ∈ sites F c, ∃ k ∈ sites F c, j ≠ k ∧ offRate (D b) j k x η R

def inaccurate (S : Finset (Coord n)) (L h : ℕ) (x η : ℝ) (R : Tape n J) :=
  deficient F c S (allBlocks D L) (future h) z R ∨ irregular F c D x η R

variable {x η d : ℝ} {R : Tape n J}

theorem all_rates (hf : ¬irregular F c D x η (recordOf F R c))
    (b : B) {j k : J} (hj : F j = c) (hk : F k = c) (hne : j ≠ k) :
    |x*Renewal.power (hits (D b) R j k) - (D b).len| < 3*η*(D b).len := by
  by_contra! h
  apply hf
  refine ⟨b,mem_univ _,j,mem_filter.mpr ⟨mem_univ _,hj⟩,
    k,mem_filter.mpr ⟨mem_univ _,hk⟩,hne,?_⟩
  unfold offRate
  rwa [hits_local _ _ hj hk]

theorem rate_cost (hd : Layout S D) (hw : width F M) (hx : 0 < x) (hc : x*M ≤ η)
    (hη : η ≤ 1) (hd' : 2 ≤ d) (hl : ∀ b, d ≤ x*(D b).len) :
    chance (trialLaw F c S z x) (irregular F c D x η) ≤
      Fintype.card B * (M * (M * (384/(d*η^2)))) := by
  have hn := trial_nn F c S z hx.le
  have hd₀ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hd'
  have hM : ((sites F c).card:ℝ) ≤ M := by exact_mod_cast hw c
  have hh := (mul_le_mul_of_nonneg_left hM hx.le).trans hc
  unfold irregular
  rw [← card_univ (α := B)]
  apply union_bound hn
  intro b _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by positivity))
  apply union_bound hn
  intro j hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by positivity))
  apply union_bound hn
  intro k hk
  by_cases hne : j = k
  · simp only [hne,ne_eq,not_true_eq_false,false_and,chance,ite_false,sum_const_zero]
    positivity
  have ht := trial_tail (D b) z (hd.sub b) (mem_filter.mp hj).2 (mem_filter.mp hk).2
    hne hx hh hη (hd'.trans (hl b))
  apply (chance_mono hn (fun Y h => h.2)).trans (ht.trans ?_)
  have hη' : 0 < η := (mul_pos hx (lt_of_lt_of_le (by norm_num) (dim_lower
    (mem_filter.mp hj).2 (mem_filter.mp hk).2 hne))).trans_le hh
  gcongr
  exact hl b

end AH.Census.Group
