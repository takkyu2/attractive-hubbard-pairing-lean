module

public import Pairing.MistChain
public import Pairing.MistSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint cost of separated centers visited by a tour of bounded length -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

variable {P D A B U : Finset (Site n)}

def toll (β i : ℕ) := tax β i * (64*(width i:ℝ)^2)

theorem toll_nn (β i : ℕ) : 0 ≤ toll β i := mul_nonneg (tax_pos ..).le (by positivity)

theorem chain_cost (hb : Bound μ E β S V c) (i k : ℕ) (x : Site n) (m : ℕ) :
    μ (fun o => bit (chain E o i k S x m) * V o) ≤ boost i m * toll β i ^ k * c := by
  induction k generalizing S V c x m with
  | zero =>
    simp only [chain,bit_true trivial,one_mul,pow_zero,mul_one]
    exact hb.total.trans (le_mul_of_one_le_left hb.pos (one_le_pow₀ (by norm_num)))
  | succ k ih =>
    let H (y : Site n) (o : Ω) := S (i,y) ∧ E o (i,y) ∧ dist x y ≤ m ∧
      chain E o i k (fun b => S b ∧ distant (i,y) b) y (m-dist x y)
    let a := boost i m * toll β i ^ k * (tax β i*c)
    have hn : 0 ≤ a := mul_nonneg (mul_nonneg (boost_pos ..).le (pow_nonneg (toll_nn ..) _))
      (mul_nonneg (tax_pos ..).le hb.pos)
    have h₁ (y : Site n) :
        μ (fun o => bit (H y o)*V o) ≤ damping i (dist x y)*a := by
      by_cases ha : S (i,y) ∧ dist x y ≤ m
      · have hh := ih (hb.more ha.1) y (m-dist x y)
        refine le_trans ?_ (le_trans hh ?_)
        · apply le_of_eq
          exact μ.congr fun o => by
            simp only [H,ha.1,ha.2,true_and,bit_and]
            ring
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (boost_sub i ha.2) (pow_nonneg (toll_nn ..) _)) (mul_nonneg (tax_pos ..).le hb.pos)).trans_eq ?_
        change _ * (tax β i*c) = _
        unfold a
        ring
      have ht (o : Ω) : ¬H y o := fun he => ha ⟨he.1,he.2.2.1⟩
      simp only [bit_false (ht _),zero_mul,Mean.const]
      exact mul_nonneg (damp_pos ..).le hn
    have h₂ := any_le (μ := μ) (J := univ) (P := H)
      (g := fun y => damping i (dist x y)*a) hb.nn (fun y _ => h₁ y)
    rw [← sum_mul] at h₂
    have hu (o) : chain E o i (k+1) S x m ↔ ∃ y ∈ univ, H y o := by simp [chain,H]
    simp_rw [hu]
    refine (h₂.trans (mul_le_mul_of_nonneg_right (damp_total i x) hn)).trans_eq ?_
    unfold a toll
    rw [pow_succ]
    ring

end AH.Risk
