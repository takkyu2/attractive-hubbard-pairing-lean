module

public import Pairing.DressedEdge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identifying the effective interaction in a tested electronic commutator -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation

variable {X : Type} [Fintype X] {x y : X} {A B C T : Op X} {β ρ r s : ℝ}

def credit (x y : X) :=
  (pair x x + pair y y) + (pair x x + pair y y) - pairEnergy x y

theorem credit_bound (x y : X) : Bound (credit x y) 10 := by
  have hn := (pair_bound x x).add (pair_bound y y)
  have hc : Bound (countBoth x y) 1 := (pair_bound ..).unit_mul (pair_bound ..)
  rw [credit,pairEnergy,pairGrad_eq]
  exact ((hn.add hn).sub ((hn.sub ((pair_bound x y).add (pair_bound y x))).add
    (hc.add hc))).mono (by norm_num)

def extra (x y : X) := link x y * link x y - (2:ℝ) • credit x y
theorem extra_bound (x y : X) : Bound (extra x y) 36 :=
  (((link_bound ..).mul (link_bound ..) (by norm_num) (by norm_num)).sub
    ((credit_bound x y).smul (by norm_num : (0:ℝ) ≤ 2))).mono (by norm_num)

theorem extra_zero (h : x ≠ y) (hx : mismatch x * C = 0) (hy : mismatch y * C = 0) :
    extra x y * C = 0 := by
  have hn {z : X} (hz : mismatch z * C = 0) (s : Bool) :
      num s z * C = pair z z * C := by
    have hf : num s z * num (!s) z = pair z z := by
      cases s
      · exact num_eq _
      · rw [Bool.not_true,commute_n,num_eq]
    have he : num s z * mismatch z = num s z - pair z z := by
      rw [mismatch_expand s,hf,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_add,n_sq,hf,num_pair]
      abel
    exact sub_eq_zero.mp (by rw [← Matrix.sub_mul,← he,mul_assoc,hz,mul_zero])
  have he {z w : X} (hz : mismatch z * C = 0) (hw : z ≠ w) : exchange z w * C = 0 := by
    have hs : sing true z * C = 0 := by
      rw [sing,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc,hn hz (!true),
        ← Matrix.mul_assoc,num_pair,hn hz,sub_self]
    rw [← exchange_right hw,mul_assoc,hs,mul_zero]
  have hc (s : Bool) : num s x * num s y * C = countBoth x y * C := by
    rw [countBoth,Matrix.mul_assoc,hn hy,← Matrix.mul_assoc,(num_pair_comm ..).eq,
      Matrix.mul_assoc,hn hx,← Matrix.mul_assoc,(pair_comm ..).eq]
  rw [extra,link_sq h,credit,pairEnergy,pairGrad_eq]
  simp only [siteN,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,hc,he hx h,he hy h.symm,hn hx,hn hy]
  module

theorem extra_small (h : Rare T β ρ) (he : x ≠ y) (hp : Preserves B)
    (ha : Bound A r) (hr : 0 ≤ r) (hb : Bound B s) (hs : 0 ≤ s) :
    |ev T β (A * extra x y * B)| ≤ 144*ρ*r*s := by
  let C := B - B * mismatch x
  have hc : mismatch x * C = 0 := by
    rw [show C = _ from rfl,Matrix.mul_sub,← mul_assoc,(hp x).eq,mul_assoc,mismatch_sq,sub_self]
  have hy : mismatch y * C = C * mismatch y := by
    unfold C
    rw [Matrix.mul_sub,Matrix.sub_mul,← mul_assoc,(hp y).eq,mul_assoc,(mm_comm y x).eq,mul_assoc]
  have hz : extra x y * (C - C * mismatch y) = 0 := by
    apply extra_zero he
    · rw [Matrix.mul_sub,← mul_assoc,hc,zero_mul,sub_zero]
    rw [Matrix.mul_sub,← mul_assoc,hy,mul_assoc,mismatch_sq,sub_self]
  have hd : A * extra x y * B =
      A * extra x y * B * mismatch x + A * extra x y * C * mismatch y := by
    rw [Matrix.mul_sub] at hz
    have hq := sub_eq_zero.mp hz
    rw [mul_assoc _ _ (mismatch y),mul_assoc A (extra x y) (C * mismatch y),← hq,
      ← mul_assoc,show C = B - B * mismatch x from rfl,Matrix.mul_sub,← mul_assoc,add_sub_cancel]
  have h₁ := ha.mul (extra_bound x y) hr (by norm_num)
  have h₂ := hb.sub (hb.mul (mismatch_bound x) hs (by norm_num))
  rw [hd,ev_add]
  apply (abs_add_le ..).trans
  exact (add_le_add (h.right x (h₁.mul hb (by positivity) hs) (by positivity))
    (h.right y (h₁.mul h₂ (by positivity) (by positivity)) (by positivity))).trans_eq (by ring)

theorem extra_ad (h : Rare T β ρ) (he : x ≠ y) (hp : Preserves B)
    (ha : Bound A r) (hr : 0 ≤ r) (hb : Bound B s) (hs : 0 ≤ s) :
    |ev T β (A * ad (extra x y) B)| ≤ 288*ρ*r*s := by
  have hi : Bound (1 : Op X) 1 := unit_bound _
  have e := extra_small h he (B := 1) (fun _ => Commute.one_right _) (ha.mul hb hr hs)
    (by positivity) hi zero_le_one
  rw [mul_one] at e
  rw [ad,Matrix.mul_sub,← mul_assoc,← mul_assoc,ev_sub]
  exact ((abs_sub ..).trans (add_le_add (extra_small h he hp ha hr hb hs) e)).trans_eq (by ring)

end AH.Effective
