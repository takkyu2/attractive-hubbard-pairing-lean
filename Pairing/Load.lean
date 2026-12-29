module

public import Pairing.LocalHops
public import Pairing.LocalLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local control of the virtual energy in an inhomogeneous state -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Swarm
open GibbsTrace Effective

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] {δ : I → X}
  {A : Op X} {ν β : ℝ}

def amount (A : Op X) (β : ℝ) (x : X) := ev A β (siteN x)
def load (δ : I → X) (A : Op X) (β ν : ℝ) (x : X) :=
  ν + amount A β x + ∑ j, amount A β (near δ x j)

variable (δ) (ha : A.IsSymm) (β) (hv : 0 < ν)
local notation "F" => amount A β
local notation "D" => load δ A β ν
include ha hv
theorem dominates (x : X) :
    ν ≤ D x ∧ F x ≤ D x ∧ ∀ j, F (near δ x j) ≤ D x := by
  have hf (y : X) : 0 ≤ F y := Block.site_nn ha β y
  have hn := sum_nonneg (s := univ) fun j _ => hf (near δ x j)
  refine ⟨by unfold load; linarith only [hn,hf x],
    by unfold load; linarith only [hn,hv],fun j => ?_⟩
  apply (single_le_sum (f := fun j => F (near δ x j)) (fun _ _ => hf _) (mem_univ j)).trans
  exact le_add_of_nonneg_left (add_nonneg hv.le (hf x))

omit [AddCommGroup X] [Fintype I] hv in
theorem root_c (x : X) (s : Bool) : rms A β (c s x) ≤ Real.sqrt (F x) := by
  apply Real.sqrt_le_sqrt
  change ev A β (num s x) ≤ _
  have hh (s : Bool) : 0 ≤ ev A β (num s x) := ev_square ha β _
  rw [amount,siteN,ev_add]
  cases s
  · exact le_add_of_nonneg_right (hh _)
  exact le_add_of_nonneg_left (hh _)

theorem local_commutator (x : X) (s r : Bool) (e : Arc X I) :
    rms A β (ad (hop r (dst δ e) (src δ e)) (lower s x)) ≤
      2 * Real.sqrt (D x) * incidence δ x e := by
  have hc := dominates δ β ha hv x
  have hh : rms A β (lower s x) ≤ Real.sqrt (D x) := by
    rw [lower_reversed]
    exact (rms_contract ha β (vacancy_bound ..) _).trans
      ((root_c β ha ..).trans (Real.sqrt_le_sqrt hc.2.1))
  by_cases he : dst δ e = x ∨ src δ e = x
  · have hi : 1 ≤ incidence δ x e := by
      unfold incidence
      rcases he with h|h <;> rw [ite_eq_left h] <;> split <;> norm_num
    have hs : F (src δ e) ≤ D x := by
      rcases he with h|h
      · subst x
        rcases e with ⟨⟨y,i⟩,b⟩
        cases b
        · simpa [src,dst,near,offset] using (dominates δ β ha hv (y+δ i)).2.2 (i,true)
        simpa [src,dst,near,offset] using (dominates δ β ha hv y).2.2 (i,false)
      rw [h]; exact hc.2.1
    have ht : rms A β (hop r (dst δ e) (src δ e)) ≤ Real.sqrt (D x) :=
      (rms_contract ha β (c_bound ..).transp _).trans
        ((root_c β ha ..).trans (Real.sqrt_le_sqrt hs))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hi)
    rw [ad,two_mul]
    apply (rms_sub ha β _ _).trans
    exact add_le_add ((rms_contract ha β (hop_bound ..) _).trans hh)
      ((rms_contract ha β (lower_bound ..) _).trans ht)
  rw [not_or] at he
  rw [disjoint_lower _ _ he.1 he.2]
  simp [rms,ev,incidence,he.1,he.2]

theorem error_radius {u : Arc X I → ℝ} (hu : ∀ e, |u e| ≤ 2) (s : Bool)
    (x : X) {t : ℝ} (ht : 0 < t) :
    rms A β ((-t) • ad (walk δ u) (lower s x)) ≤
    32 * Fintype.card I * t * Real.sqrt (D x) := by
  have he (e : Arc X I) : rms A β (ad (u e • bond δ e) (lower s x)) ≤
      8 * Real.sqrt (D x) * incidence δ x e := by
    rw [ad_smul,rms_smul ha,bond,ad_add]
    apply (mul_le_mul (hu e) ((rms_add ha β _ _).trans
      (add_le_add (local_commutator δ β ha hv x s false e) (local_commutator δ β ha hv x s true e)))
      (rms_nonneg ..) (by norm_num)).trans_eq
    ring
  rw [rms_smul ha,abs_neg,abs_of_pos ht,walk,ad_sum]
  apply (mul_le_mul_of_nonneg_left ((rms_sum ha β _ _).trans (sum_le_sum fun e _ => he e))
    ht.le).trans_eq
  rw [← Finset.mul_sum,incidence_mass]
  ring

end AH.Swarm
