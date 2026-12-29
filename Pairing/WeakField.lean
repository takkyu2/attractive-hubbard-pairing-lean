module

public import Pairing.CutHamiltonian
public import Pairing.Reservoir
public import Pairing.PatchCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Suppression of odd operators also in a weak nonconstant field -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace

variable {X Y : Type} [Fintype X] [AddCommGroup X] [Fintype Y] [AddCommGroup Y]
  {t U ν β : ℝ} {δ : Bool → X} {ε : Bool → Y} {f : Y → X} {w : Arc X Bool → ℝ}

structure Flat (ν : ℝ) (w : Arc X Bool → ℝ) : Prop where
  even : ∀ a, w (rev a) = w a
  close : ∀ a, |w a - 1| ≤ ν^2

structure Fit (δ : Bool → X) (ε : Bool → Y) (f : Y → X) (η : Y → Dir Bool → ℝ) : Prop where
  inj : Function.Injective f
  nn : ∀ y j, 0 ≤ η y j
  interior : ∀ y j, η y j < 1 → near δ (f y) j = f (near ε y j)

theorem fit_patch {l n : ℕ} (hw : side l ≤ side n) (x : Plane n) :
    Fit (square n) (square l) (patch l x) seam :=
  ⟨patch_inj hw x,seam_nn,near_patch x⟩

local notation "d" => Fintype.card Bool
local notation "m" => chem d t U ν
local notation "A" => electric δ t U m w
local notation "J" => scale t U

variable (h : Region t U ν β) (hw : Flat ν w)
include h
theorem cold2 : Cold d t U ν β := h.window.cold (.inl Fintype.card_bool)
theorem Jpos : 0 < J := (cold2 h).Jpos
theorem small_radius : defectRadius d t U β ≤ 500*(t/U) := by
  have hc := cold2 h
  have he := hc.exp_small
  have he' : (t/U)^2 ≤ t/U := by
    rw [sq]
    exact mul_le_of_le_one_right (div_nonneg h.ht.le h.hU.le) ((div_le_one h.hU).mpr hc.t_le)
  rw [defectRadius,Fintype.card_bool,Nat.cast_ofNat,mul_div_assoc (192*2:ℝ) t U]
  linarith only [he,he',div_nonneg h.ht.le h.hU.le]

theorem tiny_radius : defectRadius d t U β ≤ ν^2 := by
  linarith only [small_radius h,h.small,sq_nonneg ν]

include hw
omit [Fintype X] [AddCommGroup X] in
theorem Flat.le (a : Arc X Bool) : |w a| ≤ 2 := by
  have e := abs_le.mp (hw.close a)
  have h1 : ν^2 ≤ 1 := by nlinarith only [h.hν,h.one]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable (δ)
theorem single_site (x : X) : ev A β (mismatch x) ≤ ν^2 := by
  have h1 : ν^2 ≤ 1 := by nlinarith only [h.hν,h.one]
  have hc := cold2 h
  refine (density_mismatch δ h.ht.le h.hU hc.μle hc.hβ hw.even (hw.le h) x).trans ?_
  exact (pow_le_pow_left₀ (radius_nn d h.ht.le h.hU.le _) (tiny_radius h) 2).trans
    (by rw [sq (ν^2)]; exact mul_le_of_le_one_right (sq_nonneg _) h1)

omit [AddCommGroup Y] in
theorem singles_le (f : Y → X) : ev A β (singles f) ≤ ν^2 * Fintype.card Y := by
  rw [singles,ev_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using sum_le_sum
    (s := univ) fun y _ => single_site δ h hw (f y)

theorem weak_hop {x y : X} (hxy : x ≠ y) (s : Bool) :
    t * |ev A β (hop s x y)| ≤ 500*J := by
  have hc := cold2 h
  have he := hop_thermal δ h.ht.le h.hU hc.μle hc.hβ hw.even (hw.le h) s hxy
  apply (mul_le_mul_of_nonneg_left he h.ht.le).trans
  rw [show J = 2*t*(t/U) by unfold scale; ring]
  linarith only [mul_le_mul_of_nonneg_left (small_radius h) h.ht.le]

theorem odd_weak {x : X} {B : Op X} (ho : OddAt x B) {r : ℝ} (hb : Bound B r) (hr : 0 ≤ r) :
    |ev A β B| ≤ 2*r*ν^2 := by
  have k := electric_symm δ t U m hw.even
  have hc := cold2 h
  have hm : rms A β (mismatch x) ≤ ν^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [rms_sq k,mismatch_t,mismatch_sq]
    exact (density_mismatch δ h.ht.le h.hU hc.μle hc.hβ hw.even (hw.le h) x).trans
      (pow_le_pow_left₀ (radius_nn d h.ht.le h.hU.le _) (tiny_radius h) 2)
  apply (ho.estimate k β).trans
  rw [mul_comm (2*r),two_mul]
  exact mul_le_mul hm (add_le_add (rms_bound k β hb hr) (rms_bound k β hb.transp hr))
    (add_nonneg (rms_nonneg ..) (rms_nonneg ..)) (sq_nonneg _)

theorem weak_fan (hs : Simple δ) (x : X) :
    ev A β (fan δ x * fan δ x) ≤
    (∑ j, ev A β (spokes δ x j * spokes δ x j)) + 512*ν^2 := by
  have e (j k : Dir Bool) : ev A β (spokes δ x j * spokes δ x k) ≤
      (if k = j then ev A β (spokes δ x j * spokes δ x j) else 0) + 32*ν^2 := by
    by_cases eq : k = j
    · subst k
      simp only [ite_true,le_add_iff_nonneg_right]; positivity
    rw [ite_eq_right eq,zero_add]
    have h₁ : OddAt (near δ x j) (spokes δ x j) := by
      rw [spokes,link_symm]
      exact odd_link (hs.distinct δ x j)
    have h₂ : Commute (mismatch (near δ x j)) (spokes δ x k) :=
      even_link (hs.distinct δ x j).symm ((hs.unique δ x).ne eq)
    refine (le_abs_self _).trans ?_
    have he := odd_weak δ h hw (h₁.mul_right h₂)
      ((link_bound ..).mul (link_bound ..) (by norm_num) (by norm_num)) (by norm_num)
    norm_num at he
    exact he
  rw [fan,Finset.sum_mul,ev_sum]
  simp only [Finset.mul_sum,ev_sum]
  apply (sum_le_sum fun j _ => sum_le_sum fun k _ => e j k).trans
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,dir_card,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,Fintype.card_bool]
  exact le_of_eq (by ring)

end AH.Block
