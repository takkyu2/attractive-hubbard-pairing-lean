module

public import Pairing.Circuit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging a spacetime potential on each directed edge -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wire

variable {n : ℕ} {X I W : Type} [AddCommGroup X] [Fintype I]
  (r : Rays n X W) (δ : I → X) {a b : ℝ} {p : Node n X → ℝ}
local notation "E" => Edge n X I W
local notation "L" => net r δ

structure Smooth (δ : I → X) (p : Node n X → ℝ) (a : ℝ) (R : ℝ := 2) : Prop where
  clock : ∀ t x, |p (t+1,x) - p (t,x)| ≤ a/2
  spatial : ∀ t x j, p (t,near δ x j) - p (t,x) ≤ Real.log R

omit [Fintype I] [AddCommGroup X] in
theorem cost_nn (hb : 0 ≤ b) (e : E) : 0 ≤ cost a b e := by
  rcases e with _|(_|_) <;> simp only [cost] <;> positivity

omit [Fintype I] [AddCommGroup X] in
theorem factor_one (e : E) : 1 ≤ factor e := by cases e <;> norm_num [factor]

private theorem loss (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Real.exp (-(a/2)) ≤ 1 - a/4 := by
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a/2)) (by linarith : 0 ≤ 1-a/4)
  nlinarith only [h,ha,ha']

variable {R : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hc : 128 * Fintype.card I * b * R ≤ a)
  (hp : Smooth δ p a R)
include hp

include ha ha' in
theorem vertical_price (z : Node n X) (s : Bool) :
    tilt L (cost a b) p (leave z s) * factor (leave (I := I) (W := W) z s) ≤ 1 - a/4 := by
  rcases z with ⟨t,x⟩
  suffices he : p (dst r δ (leave (t,x) s)) - p (t,x) ≤ a/2 by
    change (Real.exp (-a) * Real.exp (p (dst r δ (leave (t,x) s)) -
      p (src r (leave (I := I) (t,x) s))))*1 ≤ _
    rw [mul_one,src_leave,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [he])).trans (loss ha ha')
  cases s
  · exact (abs_le.mp (hp.clock t x)).2
  have he := (abs_le.mp (hp.clock (t-1) x)).1
  rw [sub_add_cancel] at he
  change p (t-1,x) - p (t,x) ≤ _
  linarith only [he]

include hb hR in
theorem horizontal_price (z : Node n X) :
    (∑ j ∈ fanout z, tilt L (cost a b) p j * factor j) ≤ 32 * Fintype.card I * b * R := by
  rw [fanout,sum_image (side_inj z).injOn]
  have h (j : Move I) : tilt L (cost a b) p (sideway z j) * factor (sideway (W := W) z j) ≤
      8*b*R := by
    have he : Real.exp (p (z.1,near δ z.2 j.1) - p z) ≤ R := by
      exact (Real.exp_le_exp.mpr (hp.spatial z.1 z.2 j.1)).trans_eq (Real.exp_log hR)
    change 4*b*Real.exp (p (z.1,near δ z.2 j.1)-p z)*2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left he hb]
  apply (sum_le_sum fun j _ => h j).trans
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,dir_card,Fintype.card_bool]
  push_cast
  exact le_of_eq (by ring)

include ha ha' hb hc hR in
theorem wide_price (i : E) : (∑ j ∈ (L).next i, tilt L (cost a b) p j * factor j) ≤ factor i := by
  change (∑ j ∈ choices r δ i, tilt L (cost a b) p j * factor j) ≤ factor i
  let z := dst r δ i
  rcases i with ⟨y,s⟩|i
  · change (∑ j ∈ insert (leave z s) (fanout z), tilt L (cost a b) p j * factor j) ≤ 1
    rw [sum_insert (leave_not z s)]
    linarith only [vertical_price (b := b) r δ ha ha' hp z s,horizontal_price r δ hR hb hp z,hc]
  change (∑ j ∈ {leave z false,leave z true}, tilt L (cost a b) p j * factor j) ≤ 2
  rw [sum_insert (by simp [leave]),sum_singleton]
  linarith only [vertical_price (b := b) r δ ha ha' hp z false,
    vertical_price (b := b) r δ ha ha' hp z true,ha]

omit hp in
theorem price (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hc : 256 * Fintype.card I * b ≤ a)
    (hp' : Smooth δ p a) (i : E) :
    (∑ j ∈ (L).next i, tilt L (cost a b) p j * factor j) ≤ factor i :=
  wide_price r δ (by norm_num) ha ha' hb (by linarith only [hc]) hp' i

end AH.Wire
