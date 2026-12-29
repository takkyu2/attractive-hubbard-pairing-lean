module

public import Pairing.PlateFee
public import Pairing.PlanarSite
public import Pairing.ListFixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Independent choices of supply, capacity and repair parameters -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Plate
open Function QXY QXY.Ray QXY.Dipole Quotas

variable {n : ℕ} {a : Site n} {η H B Z D b δ ζ : ℝ}
  {J Ω : Type} [Fintype J] {μ : Mean Ω}

open Risk Label

def star := twice (twice required)
def cells := reserveFor (reserveFor star)
def starting := twice cells
def allowance := min (1/16) (min (tax starting 0) (tax star 0 / 8))

theorem allowance_pos : 0 < allowance :=
  lt_min (by norm_num) (lt_min (tax_pos ..) (div_pos (tax_pos ..) (by norm_num)))

structure Rates (η D : ℝ) where
  h : ℕ
  R : ℕ
  b : ℝ
  B : ℝ
  H : ℝ
  hpos : 0 < h
  Bpos : 0 < B
  Hpos : 0 < H
  gap : Tie.Window (1000000*h) R (margin required)
  cap : D*H ≤ Real.exp b * R
  budget : 4*(max (Tie.cost (1000000*h) (margin required) softness b) 0 + 2)+20736+1 ≤
    softness/4*((h:ℝ)^2/4)
  eligible : 4*(2*Low.price η B ((R:ℝ)+((1000000*h+h:ℕ):ℝ))) ≤ tax star 0
  surplus : Low.price η H B ≤ tax starting 0
  pins : 2*Low.price η H 0 ≤ 1/8

theorem discounts {A r s q : ℝ} (hr : 0 < r) (hs : s ≤ r)
    (ha : 8 ≤ η*A) (ha' : 1 ≤ A) (hq : 0 < q) (hm : -Real.log q ≤ r) :
    Low.price η (A*r) (r+s) ≤ q ∧ Low.price η (A*(A*r)) (A*r) ≤ q ∧
    Low.price η (A*(A*r)) 0 ≤ q := by
  have he {t u : ℝ} (ht : r ≤ t) (hu : u ≤ 2*t) : Low.price η (A*t) u ≤ q := by
    rw [Low.price,← Real.le_log_iff_exp_le hq]
    have hp := hr.le.trans ht
    linarith only [ht,hu,hp,hm,mul_le_mul_of_nonneg_right ha hp]
  have hh := le_mul_of_one_le_left hr.le ha'
  exact ⟨he le_rfl (by linarith),he hh (by linarith),he hh (by linarith)⟩

theorem choose (hη : 0 < η) (D : ℝ) : Nonempty (Rates η D) := by
  let A := 8/η+1
  let b := D*A*A
  obtain ⟨h,hp,hb⟩ := budget_size b (margin required) softness soft_pos
  obtain ⟨R,hr,hs,hm⟩ := radius_size h (1000000*h) (margin_pos required) (-Real.log allowance)
  have hp' : 0 < (R:ℝ) := by exact_mod_cast hr.pos
  have ha : 8 ≤ η*A := by unfold A; field_simp; linarith
  have ha' : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  have hA : 0 < A := zero_lt_one.trans_le ha'
  have hk : ((1000000*h+h:ℕ):ℝ) ≤ R := by rw [Nat.cast_add]; exact hs
  obtain ⟨ht,hu,hv⟩ := discounts hp' hk ha ha' allowance_pos hm
  refine ⟨⟨h,R,b,A*R,A*(A*R),hp,by positivity,by positivity,hr,?_,hb,?_,?_,?_⟩⟩
  · have hc : b ≤ Real.exp b := by linarith only [Real.add_one_le_exp b]
    exact (show D*(A*(A*R)) = b*R by unfold b; ring).le.trans
      (mul_le_mul_of_nonneg_right hc hp'.le)
  · have hw : allowance ≤ tax star 0 / 8 :=
      (min_le_right ..).trans (min_le_right ..)
    linarith only [ht,hw]
  · exact hu.trans ((min_le_right ..).trans (min_le_left ..))
  have hw : allowance ≤ 1/16 := min_le_left ..
  linarith only [hv,hw]

end AH.Plate
