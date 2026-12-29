module

public import Pairing.CubeGrants
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transferring a joint law for marks to a joint law on their entire union -/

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

theorem Grants.peel (h : Grants μ Z c p) (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ p i)
    (hq : 0 < q) (h₁ : q ≤ 1) (hg : light G q p) (hs : Disjoint D (S.biUnion G)) :
    μ (test Z G D S) ≤ (c*∏ i ∈ S, p i)*q^D.card := by
  induction hn : D.card using Nat.strong_induction_on generalizing S D with
  | ind k ih =>
    rcases D.eq_empty_or_nonempty with hD|⟨x,hx⟩
    · subst D
      simp only [card_empty] at hn
      subst k
      unfold test
      simpa only [empty_subset,and_true,pow_zero,mul_one] using h S
    have hpr := prod_nonneg (s := S) (fun i _ => hp i)
    apply (μ.mono (test_drop Z hx hs)).trans
    rw [μ.total (fun i => test Z G (D \ G i) (insert i S))]
    refine le_trans ?_ (mul_le_of_le_one_right
      (show 0 ≤ (c*∏ i ∈ S, p i)*q^k by positivity) (hg x))
    rw [mul_sum,← hn]
    apply sum_le_sum
    intro i hi
    have he := (mem_filter.mp hi).2
    have hlt : (D \ G i).card < k := by
      rw [← hn]
      exact card_lt_card ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 he⟩
    have hi' : i ∉ S := fun hh =>
      disjoint_left.mp hs hx (mem_biUnion.mpr ⟨i,hh,he⟩)
    have := hp i
    apply (ih _ hlt (grant_disjoint (i := i) hs) rfl).trans
    rw [prod_insert hi']
    apply (mul_le_mul_of_nonneg_left (drop_cost hq h₁ D (G i))
      (show 0 ≤ c*(p i*∏ i ∈ S, p i) by positivity)).trans_eq
    ring

theorem Grants.union (h : Grants μ Z c p) (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ p i)
    (hq : 0 < q) (h₁ : q ≤ 1) (hg : light G q p) :
    Sparse μ (fun o => (Z o).biUnion G) c q := by
  intro D
  have hh := h.peel (S := ∅) (D := D) hc hp hq h₁ hg (by simp)
  unfold test at hh
  simpa only [empty_subset,true_and,prod_empty,mul_one] using hh

theorem Sparse.down {Y : Ω → Finset (Cell n)} (h : Sparse μ X c q)
    (hs : ∀ o, Y o ⊆ X o) : Sparse μ Y c q :=
  fun D => (μ.mono fun o => bit_mono fun hd => hd.trans (hs o)).trans (h D)

end AH.Cubic
