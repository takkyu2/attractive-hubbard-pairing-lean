module

public import Pairing.SectorGap
public import Pairing.RecordBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! # The two exceptional clock events for recognizing moving pairs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {J C : Type} [Fintype J] (F : J → C) (c : C) {n : ℕ}
  (S : Finset (Coord n)) (T : Finset (Finset (Coord n)))
  (W : Coord n → Finset (Coord n)) (z : State J n) {x : ℝ}

def missing (Y : Tape n J) :=
  ∃ j ∈ sites F c, ∃ t ∈ T, ∀ i ∈ t, ¬present j (Y i)

def danger := (changes F c S z).biUnion W

def premature (Y : Tape n J) :=
  ∃ j ∈ sites F c, ∃ i ∈ danger F c S W z, present j (Y i)

def deficient (Y : Tape n J) := missing F c T Y ∨ premature F c S W z Y

theorem union_bound {Ω D : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ Y, 0 ≤ w Y)
    (G : D → Ω → Prop) (T : Finset D) {p : ℝ}
    (hh : ∀ d ∈ T, chance w (G d) ≤ p) :
    chance w (fun Y => ∃ d ∈ T, G d Y) ≤ T.card * p := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (chance_union hw G T).trans (sum_le_sum hh)

local notation "P" => trialLaw F c S z x
variable {M : ℕ} (hw : width F M) (hx : 0 ≤ x)
include hw hx

theorem dry_cost {L : ℕ} (hc : x*M ≤ 1) (hT : ∀ t ∈ T, t ⊆ S ∧ L ≤ t.card) :
    chance P (missing F c T) ≤ M * (T.card * Real.exp (-(x*L/2))) := by
  have he : ((sites F c).card:ℝ) ≤ M := by exact_mod_cast hw c
  have h₁ := trial_nn F c S z hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
  unfold missing
  apply union_bound h₁
  intro j hj
  apply union_bound h₁
  intro t ht
  apply (misses S z hx ((mul_le_mul_of_nonneg_left he hx).trans hc)
    (mem_filter.mp hj).2 (hT _ ht).1).trans
  gcongr
  exact (hT _ ht).2

theorem premature_cost {K H : ℕ} (hK : (changes F c S z).card ≤ K)
    (hW : ∀ i, (W i).card ≤ H) :
    chance P (premature F c S W z) ≤ M * (K * H * x) := by
  have he : ((sites F c).card:ℝ) ≤ M := by exact_mod_cast hw c
  have h₁ := trial_nn F c S z hx
  have hu : (danger F c S W z).card ≤ K * H := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => hW i)).trans
      ((by simp : (∑ _ ∈ changes F c S z, H) = (changes F c S z).card * H).le.trans
        (Nat.mul_le_mul_right H hK))
  have hu' : ((danger F c S W z).card:ℝ) ≤ K * (H:ℝ) := by exact_mod_cast hu
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
  unfold premature
  apply union_bound h₁
  intro j hj
  apply le_trans _ (mul_le_mul_of_nonneg_right hu' hx)
  apply union_bound h₁
  exact fun i _ => rings S z hx (mem_filter.mp hj).2 i

theorem deficient_cost {K L H : ℕ} (hc : x*M ≤ 1)
    (hT : ∀ t ∈ T, t ⊆ S ∧ L ≤ t.card) (hK : (changes F c S z).card ≤ K)
    (hW : ∀ i, (W i).card ≤ H) :
    chance P (deficient F c S T W z) ≤
      M * (T.card * Real.exp (-(x*L/2)) + K * H * x) := by
  rw [mul_add]
  exact (chance_or (trial_nn _ _ _ _ hx) _ _).trans (add_le_add
    (dry_cost F c S T z hw hx hc hT) (premature_cost F c S W z hw hx hK hW))

end AH.Census.Group
