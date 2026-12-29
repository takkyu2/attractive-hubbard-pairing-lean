module

public import Pairing.CubeToll
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Linear rather than volume costs for the full blocked part of a route -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

variable {I : Type} [Fintype I] [DecidableEq I] {p : I → ℝ} {Z : Ω → Finset I}
  {S : Finset I} {G : I → Finset (Cell n)}

variable {cost : I → ℕ} {loc : I → Cell n} {d k : ℕ}

omit [DecidableEq I] in
theorem Local.light (h : Local loc cost d k G) (hq : 0 < q) (h₁ : q ≤ 1) :
    light G q (fun i => toll d k q ^ cost i) := by
  intro x
  let b := univ.sup cost
  let S := univ.filter (fun i => x ∈ G i)
  have ha : ∀ i ∈ S, cost i-1 ∈ range (b+1) := by
    intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le ..).trans (le_sup (f := cost) (mem_univ i))))
  rw [← sum_fiberwise_of_maps_to ha]
  have h₂ (r : ℕ) (_ : r ∈ range (b+1)) :
      ∑ i ∈ S.filter (fun i => cost i-1 = r), toll d k q ^ cost i / q^(G i).card ≤
        (1/2:ℝ)^r * (1/2) := by
    let T := S.filter (fun i => cost i-1 = r)
    have he (i) (hi : i ∈ T) : cost i = r+1 := by
      have := (mem_filter.mp hi).2
      have := h.pos i
      omega
    have hc : (T.card:ℝ) ≤ (bulk d k:ℝ)^(r+1) := by
      exact_mod_cast h.count x (Nat.succ_pos r) he (fun i hi =>
        (mem_filter.mp (mem_filter.mp hi).1).2)
    refine (sum_le_sum (g := fun _ => (1/2/(bulk d k:ℝ))^(r+1)) (fun i hi => ?_)).trans ?_
    · exact (h.each hq h₁ i).trans_eq (by rw [he i hi])
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    have hp : 0 < (bulk d k:ℝ) := by exact_mod_cast bulk_pos d k
    rw [← mul_pow,mul_div_cancel₀ _ hp.ne',pow_succ]
  refine (sum_le_sum h₂).trans ?_
  rw [← sum_mul]
  linarith [half_sum (b+1)]

theorem Local.law (h : Local loc cost d k G) (hq : 0 < q) (h₁ : q ≤ 1)
    (hc : 0 ≤ c) (hm : Grants μ Z c (fun i => toll d k q ^ cost i)) :
    Sparse μ (fun o => (Z o).biUnion G) c q :=
  hm.union hc (fun _ => pow_nonneg (toll_pos _ _ hq).le _) hq h₁ (h.light hq h₁)

end AH.Cubic
