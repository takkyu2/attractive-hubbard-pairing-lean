module

public import Pairing.VeilUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Failure probability at two specified cells without an independence hypothesis -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω : Type} {μ : Mean Ω} {d : C → C → ℕ} {p : ℝ} {X : Ω → Finset C}

theorem probe_series (hp : 0 ≤ p) (hq : p ≤ 1/2) (k : ℕ) :
    (∑ i ∈ range k, p^(i+1)) ≤ 2*p := by
  induction k with
  | zero => simpa using (show 0 ≤ 2*p by positivity)
  | succ k ih =>
    rw [sum_range_succ']
    simp only [zero_add,pow_one]
    have he : (∑ i ∈ range k, p^(i+1+1)) = (∑ i ∈ range k, p^(i+1))*p := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => pow_succ p (i+1)
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right ih hp,
      mul_le_mul_of_nonneg_right hq hp]

theorem Rare.probe (h : Rare μ d X p) (hp : 0 ≤ p) (hq : p ≤ 1/2) (x : C) :
    μ (fun o => bit (x ∈ X o)) ≤ 2*p := by
  obtain ⟨E,k,he,hj⟩ := h
  have hc (o) : bit (x ∈ X o) ≤ ∑ i ∈ range k, seen E {(i,x)} o := by
    by_cases hx : x ∈ X o
    · obtain ⟨i,hi⟩ := he.covers _ _ hx
      refine le_trans ?_ (single_le_sum (f := fun j => seen E {(j,x)} o)
        (fun _ _ => bit_nn _) (mem_range.mpr (he.bound _ _ hi)))
      exact bit_mono fun _ _ hs => (mem_singleton.mp hs).symm ▸ hi
    rw [bit_false hx]
    exact sum_nonneg fun _ _ => bit_nn _
  refine (μ.mono hc).trans ?_
  rw [μ.total (fun i o => seen E {(i,x)} o)]
  refine le_trans (sum_le_sum ?_) (probe_series hp hq k)
  intro i _
  have hh : pack d {(i,x)} := by
    intro s hs t ht hne
    exact (hne ((mem_singleton.mp hs).trans (mem_singleton.mp ht).symm)).elim
  simpa only [fee,prod_singleton,rad] using hj _ hh

theorem Rare.two_probes (h : Rare μ d X p) (hp : 0 ≤ p) (hq : p ≤ 1/8) (x : Bool → C) :
    μ (fun o => bit (∃ b, x b ∈ X o)) ≤ 1/2 := by
  let F (b : Bool) o := bit (x b ∈ X o)
  have ha (o) : bit (∃ b, x b ∈ X o) ≤ F false o + F true o := by
    by_cases hx : ∃ b, x b ∈ X o
    · rw [bit_true hx]
      obtain ⟨b,hb⟩ := hx
      cases b
      · exact le_add_of_le_of_nonneg (bit_true hb).ge (bit_nn _)
      exact le_add_of_nonneg_of_le (bit_nn _) (bit_true hb).ge
    rw [bit_false hx]
    exact add_nonneg (bit_nn _) (bit_nn _)
  refine (μ.mono ha).trans ?_
  rw [μ.add]
  have hl (b) : μ (F b) ≤ 2*p := h.probe hp (by linarith) _
  linarith only [hl false,hl true,hq]

end AH.Veil
