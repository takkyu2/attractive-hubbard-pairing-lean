module

public import Pairing.StageGap
public import Pairing.SpaceRange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # A bound uniform in the number of time bands -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Sweep.Beacon
open GibbsTrace Records Census.Group

variable {X : Type} {m n k d : ℕ} {z : Coord m} {T : Record X (side n)}

variable [Fintype X] {w : Record X (side n) → ℝ} {a f D : ℝ}

theorem cramped_cost (hw : ∀ R, 0 ≤ w R) (ha : 0 ≤ a) (hf : 0 ≤ f)
    (h : ∀ S : Finset (Fin (side n)), (∑ R ∈ univ.filter (fun R => S ⊆ occupiedSteps R),
      w R) ≤ a * f ^ S.card) (k d : ℕ) (z : Coord m) :
    chance w (cramped k d z) ≤ d * (4 * a * f + k * 2 * a * f^2) := by
  have hh (S : Finset (Fin (side n))) :
      chance w (fun R => S ⊆ occupiedSteps R) ≤ a * f ^ S.card := by
    refine le_trans (le_of_eq ?_) (h S)
    rw [chance,sum_filter]
    exact sum_congr rfl fun j _ => by by_cases hj : S ⊆ occupiedSteps j <;> simp [hj]
  let S := front n k d z ∪ rear n k d z
  have hs : (S.card:ℝ) ≤ 4*d := by
    have hc := (card_union_le (front n k d z) (rear n k d z)).trans
      (Nat.add_le_add front_size rear_size)
    exact_mod_cast (hc.trans (show 2*d+2*d ≤ 4*d by omega))
  unfold cramped
  refine (chance_or hw _ _).trans (le_trans (add_le_add
    (chance_union hw (fun j R => R j ≠ none) S)
    (chance_union hw (fun j R => ∃ l ∈ following d j, R j ≠ none ∧ R l ≠ none)
      (band n k z))) ?_)
  have he (j : Fin (side n)) :
      chance w (fun R => R j ≠ none) ≤ a*f := by
    simpa [occupiedSteps] using hh {j}
  have hp (j : Fin (side n)) :
      chance w (fun R => ∃ l ∈ following d j, R j ≠ none ∧ R l ≠ none) ≤
        2*d*(a*f^2) := by
    refine (chance_union hw (fun l R => R j ≠ none ∧ R l ≠ none) (following d j)).trans ?_
    trans ∑ _l ∈ following d j, a*f^2
    · refine sum_le_sum fun l hl => ?_
      have hj : j ≠ l := ne_of_lt (Fin.lt_def.mpr (mem_filter.mp hl).2.1)
      simpa [occupiedSteps,hj,insert_subset_iff] using hh {j,l}
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast following_size j) (by positivity)
  refine (add_le_add (sum_le_sum fun j _ => he j)
    (sum_le_sum fun j _ => hp j)).trans ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hs (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (band_card z)) (by positivity))).trans_eq ?_
  ring

def clearance (k : ℕ) (D : ℝ) (y z : Coord m) :=
  ⌊(k:ℝ) / (4 * D * 2^rad (z-y))⌋₊

def Spaced (k : ℕ) (D : ℝ) (y : Coord m) (T : Record X (side n)) :=
  ∀ z, ¬cramped k (clearance k D y z) z T

theorem space_cost (hw : ∀ R, 0 ≤ w R) (ha : 0 ≤ a) (hf : 0 ≤ f)
    (h : ∀ S : Finset (Fin (side n)), (∑ R ∈ univ.filter (fun R => S ⊆ occupiedSteps R),
      w R) ≤ a * f ^ S.card) (hD : 0 < D) (k : ℕ) (y : Coord m) :
    chance w (fun T => ¬Spaced k D y T) ≤ a * (4*(k*f) + 2*(k*f)^2) / D := by
  refine (chance_mono hw (Q := fun T => ∃ z ∈ univ,
    cramped k (clearance k D y z) z T) (by simp [Spaced])).trans
    ((chance_union hw _ _).trans ?_)
  let q := a * (4*(k*f) + 2*(k*f)^2) / (4 * D)
  trans ∑ z, q * (1/2:ℝ)^rad (z-y)
  · refine sum_le_sum fun z _ => (cramped_cost hw ha hf h _ _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity :
      0 ≤ (k:ℝ)/(4*D*2^rad (z-y)))) (by positivity)).trans_eq ?_
    rw [div_pow,one_pow]
    unfold q
    field_simp
  have hsum : (∑ z, (1/2:ℝ)^rad (z-y)) = ∑ z : Coord m, (1/2:ℝ)^rad z :=
    Equiv.sum_comp (Equiv.subRight y) (fun z => (1/2:ℝ)^rad z)
  rw [← Finset.mul_sum,hsum]
  refine (mul_le_mul_of_nonneg_left (ring_total m) (by unfold q; positivity)).trans_eq ?_
  unfold q
  field_simp


variable {I : Type} [AddCommGroup X] [Fintype I] (δ : I → X) (t μ : ℝ) {U β : ℝ}
  (i : I)

def intensity (X : Type) [Fintype X] (U β : ℝ) (m : ℕ) :=
  β*U*(Fintype.card (X × Bool):ℝ) / (side m:ℝ)

theorem spaced_law (hU : 0 < U) (hβ : 0 < β) (hD : 0 < D) (m : ℕ) :
    ∀ᶠ N in atTop, ∀ n j k, N = side n → side n = j+j → side n = side m*k →
      0 < k → ∀ B : Finset (Coord m),
        chance (probMass δ t U μ β i) (fun T : Record X (side n) =>
          ∃ y ∈ B, ¬Spaced k D y T) ≤
        B.card * (2*Z δ t U μ β *
          (4*intensity X U β m + 2*(intensity X U β m)^2) / D) := by
  filter_upwards [forced δ t μ i hU hβ] with N h n j k he hj hk hk' B
  have hp : 0 < (side m:ℝ) := by unfold side; positivity
  have hz := Z_pos δ t U μ β
  have hw := prob_nn (l := side n) δ t U μ β i
  refine (chance_union hw (fun y T => ¬Spaced k D y T) B).trans ?_
  refine (sum_le_sum fun y _ => space_cost hw (by positivity)
    (by unfold forceCost dt; positivity) (h n j he hj) hD k y).trans_eq ?_
  have hi : k * forceCost X U β N = intensity X U β m := by
    rw [intensity,forceCost,dt,he,hk,Nat.cast_mul]
    field_simp
  rw [sum_const,nsmul_eq_mul,hi]

end AH.Sweep.Beacon
