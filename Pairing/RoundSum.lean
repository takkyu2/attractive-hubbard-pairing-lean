module

public import Pairing.ShadeJump
public import Pairing.RoundPace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Charging a read-out of the two central windows under the tilted law -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}

variable {M N A : Type} [Fintype M] [Fintype N] [Fintype A]
  {s : M → ℝ} {l : N → ℝ} {γ a b : ℝ}
local notation "P₀" => price I (∑ m, s m) q * price I (∑ n, l n) q

variable [Fintype B] {d : B → ℕ} {u : B → ℝ} {k : ℕ}
    (path : Word M I → Word N I → Word B I)

def samples (s : M → ℝ) (l : N → ℝ) (u : B → ℝ) : Prop :=
  ∀ b, (∃ i, s i ≤ u b ∧ ∀ m n, move (path m n b) ≤ move (m i)) ∨
    (∃ j, l j ≤ u b ∧ ∀ m n, move (path m n b) ≤ move (n j))

omit [NeZero L] in
theorem weighted_plus (s : M → ℝ) (l : N → ℝ) (q : ℝ)
    (f h : Word M I → Word N I → ℝ) :
    weighted g s l q (fun m n => f m n + h m n) =
      weighted g s l q f + weighted g s l q h := by
  simp only [weighted,add_mul,sum_add_distrib]

omit [Fintype B] in
theorem sample_move (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ m, 0 ≤ s m) (hl : ∀ n, 0 ≤ l n)
    (hs' : ∀ m, 2*d₀*s m ≤ 1) (hl' : ∀ n, 2*d₀*l n ≤ 1)
    (hw : samples path s l u) (b : B) :
    weighted g s l q (fun m n => move (path m n b)) ≤ debit I (u b)*P₀ := by
  have he {c : ℝ} (hc : c ≤ u b) : debit I c*P₀ ≤ debit I (u b)*P₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_nonneg (price_pos _ _ _).le (price_pos _ _ _).le)
  rcases hw b with ⟨i,hi,hm⟩ | ⟨j,hj,hn⟩
  · exact (weighted_le g hs hl hm).trans ((move_left g hq hq' hs hl hs' hl' i).trans (he hi))
  exact (weighted_le g hs hl hn).trans ((move_right g hq hq' hs hl hs' hl' j).trans (he hj))

theorem sample_total (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : ∀ m, 0 ≤ s m) (hl : ∀ n, 0 ≤ l n)
    (hs' : ∀ m, 2*d₀*s m ≤ 1) (hl' : ∀ n, 2*d₀*l n ≤ 1)
    (hw : samples path s l u) (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b)
    (ht : ∑ b, u b < (k:ℝ)) (a : ℝ) :
    ∑ b, weighted g s l q (fun m n => visitFee d u a (path m n) b) ≤
      (k+debit I (∑ b, u b))*P₀ := by
  have hb (b) : weighted g s l q (fun m n => visitFee d u a (path m n) b) ≤
      (lastFee d u b + debit I (u b))*P₀ := by
    rw [add_mul]
    apply le_trans _ (add_le_add
      (weighted_constant g hq hq' hs hl hs' hl' (last_nn (d := d) (u := u) b))
      (sample_move g path hq hq' hs hl hs' hl' hw b))
    rw [← weighted_plus]
    apply weighted_le g hs hl
    intro m n
    unfold visitFee; split; exact le_rfl; exact add_nonneg (last_nn _) (move_nn _)
  apply (sum_le_sum fun b _ => hb b).trans
  rw [← Finset.sum_mul,sum_add_distrib,show ∑ b, debit I (u b) = debit I (∑ b, u b)
    from (Finset.mul_sum _ _ _).symm]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (last_total hd hu ht) _)
    (mul_nonneg (price_pos _ _ _).le (price_pos _ _ _).le)

end AH.Census.Group.Heat.Motion
