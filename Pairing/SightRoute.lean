module

public import Pairing.SightLevel
public import Pairing.VeilPort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Convolution with one free jump between specified pins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable (u : Bool → Label m X)
local notation "d₀" => Veil.route (length g) u

omit [Fintype I] [Fintype X] [AddCommGroup X] in
theorem port_geometry (hd : Geometry d) : Geometry (Veil.route d u) := by
  have hm : Veil.Measure d := ⟨hd.self,hd.swap,hd.tri⟩
  have hr := hm.route u
  exact ⟨hr.self,hr.symm,hr.tri⟩

omit [Fintype I] [Fintype X] [AddCommGroup X] in
theorem tail8_anti {i j : ℕ} (h : i ≤ j) : tail8 j ≤ tail8 i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl) _)

omit [Fintype I] [Fintype X] [AddCommGroup X] in
theorem port_tail (hd : Geometry d) (x y : Label m X) :
    tail8 (Veil.route d u x y) ≤ tail8 (d x y) + tail8 (d (u false) y) + tail8 (d (u true) y) := by
  have h : d x y ≤ Veil.route d u x y ∨ d (u false) y ≤ Veil.route d u x y ∨
      d (u true) y ≤ Veil.route d u x y := by
    rw [hd.swap (u false),hd.swap (u true)]
    unfold Veil.route Veil.port
    omega
  have hp (j) : 0 ≤ tail8 j := by unfold tail8; positivity
  rcases h with he|he|he
  · exact (tail8_anti he).trans ((le_add_of_nonneg_right (hp _)).trans
      (le_add_of_nonneg_right (hp _)))
  · exact (tail8_anti he).trans ((le_add_of_nonneg_left (hp _)).trans
      (le_add_of_nonneg_right (hp _)))
  exact (tail8_anti he).trans (le_add_of_nonneg_left (add_nonneg (hp _) (hp _)))

theorem port_sum (hd : Fintype.card I ≤ 3) (x : Label m X) :
    ∑ y, tail8 (d₀ x y) ≤ 768 := by
  refine le_trans (sum_le_sum fun y _ => port_tail u (geometry g) x y) ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact (add_le_add (add_le_add (tail8_sum g hd _) (tail8_sum g hd _))
    (tail8_sum g hd _)).trans_eq (by norm_num)

theorem convolve_jump {Ω : Type} [Fintype Ω] {d : Ω → Ω → ℕ} (hd : Geometry d)
    (hc : ∀ z, ∑ w, tail8 (d z w) ≤ 768) (hb : 1 ≤ b) :
    Profile (envelope d b) 393216 := by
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

theorem port_profile (hd : Fintype.card I ≤ 3) (hb : 1 ≤ b) :
    Profile (envelope d₀ b) 393216 :=
  convolve_jump (port_geometry u (geometry g)) (port_sum g u hd) hb

end AH.Sweep.Beacon
