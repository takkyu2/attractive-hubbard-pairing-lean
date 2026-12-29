module

public import Pairing.RingTail
public import Pairing.Inflation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A convolution inequality with the original spatial and temporal exponent -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral

variable {n m l k : ℕ}

variable {X I : Type} [AddCommGroup X] [Fintype I] {δ : I → X} (g : Grid δ (side l))

theorem axis_space [Fintype X] (x : X) :
    (∑ y, ∏ i, axis (rad (height g i (y-x)))) ≤ 4^Fintype.card I := by
  let e := g.lay.toEquiv.trans (Equiv.addRight x)
  have hv (k : Torus I (side l)) : (∏ i, axis (rad (height g i (e k-x)))) =
      ∏ i, axis (rad (k i)) := by simp [height,e]
  have he : (∏ _i : I, ∑ z : Coord l, axis (rad z)) =
      ∑ k : Torus I (side l), ∏ i : I, axis (rad (k i)) :=
    Fintype.prod_sum (κ := fun _ : I => Coord l) (fun _ z => axis (rad z))
  rw [← Equiv.sum_comp e]
  simp_rw [hv]
  rw [← he,prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (axis_pos _).le) (axis_ring l) _

theorem tail8_sum [Fintype X] (hd : Fintype.card I ≤ 3) (z : Label m X) :
    ∑ w : Label m X, tail8 (length g z w) ≤ 256 := by
  rw [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum fun t _ => sum_le_sum fun y _ =>
    by_axes hd (fun i => rad (height g i (y-z.2))) (rad (z.1-t))) ?_
  simp only [← Finset.sum_mul,← Finset.mul_sum]
  have ht : ∑ t : Coord m, axis (rad (z.1-t)) ≤ 4 := by
    exact (Equiv.sum_comp (Equiv.subLeft z.1) (fun i => axis (rad i))).le.trans (axis_ring m)
  have hs := (axis_space g z.2).trans (pow_le_pow_right₀ (by norm_num) hd)
  exact (mul_le_mul hs ht (sum_nonneg fun _ _ => (axis_pos _).le) (by norm_num)).trans_eq (by norm_num)

variable {b : ℝ}

theorem rate_split (hb : 1 ≤ b) (h : l ≤ n+k) (hh : n ≤ k) :
    rate b n * rate b k ≤ 256 * rate b l * tail8 n := by
  have hp : 0 < b := by linarith
  have he : (l:ℝ)+1 ≤ 2*((k:ℝ)+1) := by
    have he' : (l:ℝ) ≤ (k:ℝ)+k := by exact_mod_cast (show l ≤ k+k by omega)
    linarith
  have ht := mul_le_mul (pow_le_pow_right₀ hb h)
    (pow_le_pow_left₀ (by positivity) he 8) (by positivity) (by positivity)
  rw [pow_add,mul_pow] at ht
  unfold rate tail8
  field_simp
  linarith only [ht]

theorem rate_chain (hb : 1 ≤ b) (h : l ≤ n+k) :
    rate b n * rate b k ≤ 256 * rate b l * (tail8 n + tail8 k) := by
  have hp := zero_lt_one.trans_le hb
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 256) (rate_pos hp l).le
  rcases le_total n k with e|e
  · exact (rate_split hb h e).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by unfold tail8; positivity)) hn)
  rw [mul_comm (rate b n)]
  rw [Nat.add_comm] at h
  exact (rate_split hb h e).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by unfold tail8; positivity)) hn)

open Wick GibbsTrace Patch

def envelope {Ω : Type} (d : Ω → Ω → ℕ) (b : ℝ) : SqR Ω :=
  Matrix.of fun i j => rate b (d i j)

theorem convolve {Ω : Type} [Fintype Ω] {d : Ω → Ω → ℕ} (hd : Geometry d)
    (hc : ∀ z, ∑ w, tail8 (d z w) ≤ 256) (hb : 1 ≤ b) :
    Profile (envelope d b) 131072 := by
  have hp := zero_lt_one.trans_le hb
  have hw := Controls.reflect (A := envelope d b) fun i j => (rate_pos hp (d i j)).le
  refine ⟨by norm_num,fun i => by simp [envelope,rate,hd.self],
    fun i j => by simp only [envelope,of_apply,hd.swap i j],hw,?_⟩
  apply (hw.mul hw).mono
  intro i j
  simp only [Matrix.mul_apply,envelope,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  refine (sum_le_sum (fun k _ => rate_chain hb (hd.tri i k j))).trans ?_
  simp_rw [hd.swap _ j,← Finset.mul_sum,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add (hc i) (hc j))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) (rate_pos hp _).le)).trans_eq
  ring

theorem torus_profile [Fintype X] (hd : Fintype.card I ≤ 3) (hb : 1 ≤ b) :
    Profile (envelope (length (m := m) g) b) 131072 :=
  convolve (geometry g) (tail8_sum g hd) hb

end AH.Sweep.Beacon
