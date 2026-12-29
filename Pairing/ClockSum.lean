module

public import Pairing.ClockExponent
public import Pairing.TiltClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the tilted comparison on the exchange time scale -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open Records Wire

variable {J X I : Type} [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I] [Nonempty I]
  (e : J ↪ X) (δ : I → X) {a b u k r : ℝ} {n : ℕ}

theorem slack_gt (ha : 0 < a) (hb : 0 < b) : 1 < slack a b := by
  unfold slack; exact lt_add_of_pos_right _ (by positivity)

theorem slack_le (hb : 0 < b) (hc : b ≤ a) : slack a b ≤ 2 := by
  have ha := hb.trans_le hc
  have he := (div_le_one ha).mpr hc
  unfold slack
  nlinarith only [he,show 0 ≤ b/a by positivity]

theorem tilted_row (z : Fock J) (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hk : 0 < k)
    (he : r = ratio a b k (Fintype.card I)) (hr : r ≤ 1) :
    ∑ w, cost e δ z w a b (slack a b) u k * shieldWeight e δ w r ≤
    Real.exp (u * expense a b k (Fintype.card I) (Fintype.card J)) * shieldWeight e δ z r := by
  simp only [cost,mul_assoc (Real.exp _),← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (discounted e δ z ha hb hu hk he hr) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,add_comm (_ / 4),sub_add_cancel]

theorem cost_sum (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : b ≤ a)
    (hx : dt (side n)*a*Fintype.card J ≤ slack a b - 1) (hk : 0 < k)
    (hr : ratio a b k (Fintype.card I) ≤ 1) :
    ∑ z : State J n, ∏ i, cost e δ (z (i-1)) (z i) a b (slack a b) (dt (side n)) k ≤
      Fintype.card (Fock J) * Real.exp (expense a b k (Fintype.card I) (Fintype.card J)) := by
  let r := ratio a b k (Fintype.card I)
  let p := expense a b k (Fintype.card I) (Fintype.card J)
  let u := dt (side n)
  have hu : 0 ≤ u := by unfold u dt; positivity
  let A : Op J := Matrix.of fun z w => cost e δ z w a b (slack a b) u k
  have ht : RowTest (fun z => shieldWeight e δ z r) (Real.exp (u*p)) A :=
    ⟨(Real.exp_pos _).le,fun z w => cost_nn e δ z w ha.le hb.le hu (slack_gt ha hb).le
      (slack_le hb hc) hx hk.le,fun z => tilted_row e δ z ha hb hu hk rfl hr⟩
  have h := (RowTest.list (k := side n) (fun _ => ht)).trace (by
    intro z
    have hd : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    unfold shieldWeight r ratio
    positivity)
  change (cycleProd (n := n) (fun _ => A)).trace ≤ _ at h
  have hs : (side n:ℝ)*u = 1 := mul_inv_cancel₀ (by unfold side; positivity)
  rw [cycle_trace,prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,← mul_assoc,hs,one_mul] at h
  exact h

theorem major_test (ha : 0 < a) (hb : 0 < b) (hc : b ≤ a)
    (hx : dt (side n)*a*Fintype.card J ≤ slack a b - 1) (hk : 0 < k)
    (hr : ratio a b k (Fintype.card I) ≤ 1) (f : Tape n J → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hf : ∀ z, ∑ R, f R ^ 2 * watch z a R ≤ (v * premium a k z)^2) :
    major e δ a b (slack a b) f ≤
      v * (Fintype.card (Fock J) * Real.exp (expense a b k (Fintype.card I) (Fintype.card J))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost_sum e δ n ha hb hc hx hk hr) hv)
  rw [major,Finset.mul_sum]
  exact sum_le_sum fun z _ =>
    tilted e δ z ha hb.le (slack_gt ha hb).le (slack_le hb hc) hx hk.le f hv (hf z)

end AH.Census
