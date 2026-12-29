module

public import Pairing.CubeUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform toll for any family of marks with linear footprint and bounded local density -/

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

structure Local (loc : I → Cell n) (cost : I → ℕ) (d k : ℕ)
    (G : I → Finset (Cell n)) : Prop where
  pos : ∀ i, 1 ≤ cost i
  degree : ∀ S : Finset I, ∀ l : ℕ, (∀ i ∈ S, cost i = l) → S.card ≤ d * (S.image loc).card
  mass : ∀ i, (G i).card ≤ k*cost i
  extent : ∀ i x, x ∈ G i → gap x (loc i) ≤ k*cost i

def bulk (d k : ℕ) := (d+1)*(2*k+1)^4
def toll (d k : ℕ) (q : ℝ) := q^k / (2 * (bulk d k:ℝ))

theorem bulk_pos (d k : ℕ) : 0 < bulk d k := by unfold bulk; positivity
theorem toll_pos (d k : ℕ) (hq : 0 < q) : 0 < toll d k q := by
  have := bulk_pos d k
  unfold toll
  positivity

theorem ball_growth (x : Cell n) (k l : ℕ) :
    (ball x (k*l)).card ≤ ((2*k+1)^4)^l := by
  have he : 2*(k*l)+1 ≤ (2*k+1)^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      refine le_trans ?_ (show (2*(k*l)+1)*(2*k+1) ≤ (2*k+1)^(l+1)
        from (Nat.mul_le_mul_right _ ih).trans_eq (pow_succ ..).symm)
      nlinarith [Nat.zero_le (k*k*l)]
  apply (ball_card x _).trans
  rw [← pow_mul,mul_comm 4,pow_mul]
  exact Nat.pow_le_pow_left he _

omit [Fintype I] [DecidableEq I] in
theorem Local.count (h : Local loc cost d k G) (x : Cell n) {S : Finset I} {l : ℕ}
    (hl : 1 ≤ l) (hs : ∀ i ∈ S, cost i = l) (hx : ∀ i ∈ S, x ∈ G i) :
    S.card ≤ (bulk d k)^l := by
  have h₁ : S.image loc ⊆ ball x (k*l) := by
    refine image_subset_iff.mpr fun i hi => inside.mpr ?_
    rw [← hs i hi]
    exact h.extent i x (hx i hi)
  rw [bulk,mul_pow]
  apply (h.degree S _ hs).trans
  refine Nat.mul_le_mul ?_ ((card_le_card h₁).trans (ball_growth ..))
  exact (Nat.le_succ d).trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < d+1) hl)

omit [Fintype I] [DecidableEq I] in
theorem Local.each (h : Local loc cost d k G) (hq : 0 < q) (h₁ : q ≤ 1) (i : I) :
    toll d k q ^ cost i / q^(G i).card ≤
      ((1/2:ℝ)/(bulk d k:ℝ)) ^ cost i := by
  have he : toll d k q = (1/2/(bulk d k:ℝ))*q^k := by unfold toll; ring
  rw [he,mul_pow,← pow_mul,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le h₁ (h.mass i)) (by positivity)

end AH.Cubic
