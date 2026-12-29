module

public import Pairing.DiffuseCells
public import Pairing.CellOverlap
public import Pairing.PhysicalCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Density scale prices for sources with comparable weights on each cell -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Supply
open GibbsTrace Spectral Cell Swarm

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  {δ : I → X} {n w k : ℕ} [NeZero w] {g : Grid δ n}
  {A : Op X} {ρ β r : ℝ} {S : Finset X} {d : X → ℝ} {p : Fin k → X → ℝ}

variable {D : ℝ}

omit [AddCommGroup X] in
theorem reach_sum (hm : ∀ i, ∑ x, p i x ≤ 1) : ∑ x, reach p x ≤ k := by
  unfold reach
  rw [sum_comm]
  exact (sum_le_sum fun i _ => hm i).trans_eq (by simp)

local notation "b" => (4*(w:ℝ))^Fintype.card I

theorem even_spread (hw : 4*w ≤ n) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x ≤ 1)
    (hD : 0 ≤ D) (hsmall : 10^11*D*ρ ≤ r)
    (hc : ∀ z, 2^Fintype.card I * (2*D*reach p z) ≤ r)
    (ht : ∀ z x, Covers g w z x → reach p x ≤ D*reach p z) :
    Spread g w ρ r p univ (fun z => 2*D*reach p z / (r*b)) := by
  have hw' := NeZero.pos w
  have hb : 0 < b := by positivity
  have hnn (z : X) : 0 ≤ reach p z := sum_nonneg fun i _ => hp i z
  refine ⟨fun z _ => div_nonneg (mul_nonneg (by positivity) (hnn z)) (by positivity),?_,?_,?_⟩
  · intro z _
    let T := univ.filter (clash g w z)
    have he : (T.card:ℝ) ≤ 2^Fintype.card I * b := by
      have he := (Nat.cast_le (α := ℝ)).mpr (clash_card (w := w) g z)
      push_cast at he
      rw [mul_pow] at he
      exact he
    rw [← Finset.sum_div,div_le_iff₀ (by positivity),one_mul]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^Fintype.card I)
    rw [Finset.mul_sum]
    apply (sum_le_sum (s := T) (fun y _ => hc y)).trans
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right he hr.le).trans_eq (by ring)
  · intro x
    rw [← sum_filter]
    let T := univ.filter (fun z => Covers g w z x)
    have he : (T.card:ℝ) = b := by
      have he := congrArg (Nat.cast : ℕ → ℝ) (cover_card g hw x)
      push_cast at he
      exact he
    rw [← Finset.sum_div,le_div_iff₀ (by positivity)]
    apply le_trans _ (sum_le_sum (s := T) (f := fun _ => 2*reach p x) fun z hz =>
      (mul_le_mul_of_nonneg_left (ht _ _ (mem_filter.mp hz).2) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (mul_assoc ..).symm)
    rw [sum_const,nsmul_eq_mul,he]
    apply le_of_eq
    field_simp
  rw [← Finset.sum_div,← Finset.mul_sum,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*D*k)*(10^11*(ρ*b)) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (reach_sum hm) (by positivity)) (by positivity)
    _ = 2*k*b * (10^11*D*ρ) := by ring
    _ ≤ 2*k*b*r := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by ring

end AH.Supply
