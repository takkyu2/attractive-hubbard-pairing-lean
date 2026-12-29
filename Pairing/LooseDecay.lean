module

public import Pairing.Loose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Maximum principle for distance tests allowing unrestricted long sources -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {σ α : Type} [Fintype σ] [LinearOrder σ] [Fintype α] [LinearOrder α]
  {P : σ → Piece} {x y : α → Ports P} {w : α → ℝ} {S : Finset α} {r p : ℝ}

namespace Ordered

variable (h : Ordered P x y w S r p) {g f : Ports P → ℝ} {a : ℝ}
    (hg : Loose P x y g f a)

variable (hp : ∀ z, 0 < g z)
include h hg hp

local notation "G" => (interior P x y w)⁻¹

theorem loose_feedback (i j : Ports P) (m : ℝ) (hm : 0 ≤ m)
    (hu : ∀ z, |G z j| * g z ≤ m * height P r z) :
    |∑ k, (basic P)⁻¹ i (y k) * w k * G (x k) j| * g i ≤
      a^2 * r * p * (m * height P r i) := by
  have hr := h.large
  have ha := hg.unit
  have hv : 1 ≤ height P r i := by unfold height; split <;> simp [hr]
  let B := portsAt P y i.1
  have he : ∑ k ∈ B, (basic P)⁻¹ i (y k) * w k * G (x k) j =
      ∑ k, (basic P)⁻¹ i (y k) * w k * G (x k) j := by
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    have hn : (y k).1 ≠ i.1 := by simpa [B,portsAt] using hk
    rw [cross_zero _ h.pieces _ _ hn.symm,zero_mul,zero_mul]
  rw [← he]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (hg.nonneg i)).trans ?_
  rw [Finset.sum_mul]
  trans ∑ k ∈ B, (r * height P r i * price P x y w r k) * (a^2 * m)
  · refine sum_le_sum fun k hk => ?_
    have he' : (y k).1 = i.1 := (mem_filter.mp hk).2
    rw [abs_mul,abs_mul]
    have hx := hg.nonneg (x k)
    have hv : 1 ≤ height P r (x k) := by unfold height; split <;> simp [hr]
    have hm' := h.loose_entry hg i k he'.symm
    calc
      _ = (|(basic P)⁻¹ i (y k)| * g i * |w k|) * |G (x k) j| := by ring
      _ ≤ _ := by
        apply le_of_mul_le_mul_right _ (hp (x k))
        apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hv)
        have ht := mul_le_mul hm' (hu (x k)) (mul_nonneg (abs_nonneg _) hx)
          ((mul_nonneg (by have hh := hg.nonneg i; positivity) (zero_le_one.trans hv)).trans hm')
        convert ht using 1 <;> ring
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.localMass _)
    (by positivity : 0 ≤ r * height P r i)) (by positivity : 0 ≤ a^2 * m)).trans_eq (by ring)

theorem loose_decay (hc : 2 * (a^2 * r * p) ≤ 1) (i j : Ports P) :
    |G i j| * g i ≤ 2 * a * r^3 * f j := by
  have hr := h.large
  have ha := hg.unit
  have hv (z : Ports P) : 0 < height P r z ∧ height P r z ≤ r := by
    unfold height; split <;> constructor <;> linarith
  obtain ⟨u,_,hh⟩ := exists_max_image univ (fun z => |G z j| * g z / height P r z)
    ⟨i,mem_univ _⟩
  let m := |G u j| * g u / height P r u
  have hm : 0 ≤ m := div_nonneg (mul_nonneg (abs_nonneg _) (hg.nonneg _)) (hv _).1.le
  have hu (z) : |G z j| * g z ≤ m * height P r z :=
    (div_le_iff₀ (hv _).1).mp (hh z (mem_univ _))
  have he : m * height P r u ≤ a * r^2 * f j * height P r u +
      a^2 * r * p * (m * height P r u) := by
    have ht : m * height P r u = |G u j| * g u := div_mul_cancel₀ _ (hv _).1.ne'
    conv_lhs => rw [ht,h.equation u j]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (hg.nonneg u)).trans ?_
    rw [add_mul]
    exact add_le_add (h.loose_initial hg u j) (h.loose_feedback hg hp u j m hm hu)
  have hk : m ≤ 2 * (a * r^2 * f j) := by
    apply le_of_mul_le_mul_right _ (hv u).1
    linarith only [he,mul_le_mul_of_nonneg_right hc (mul_nonneg hm (hv u).1.le)]
  have hz := hg.source j
  exact (hu i).trans ((mul_le_mul hk (hv i).2 (hv i).1.le (by positivity)).trans_eq (by ring))

end Ordered
end AH.Wick.Clock
