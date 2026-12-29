module

public import QXY.OpenChannels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short source paths with a specified current bound -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole

variable {n : ℕ} {x y z : Site n} {u t a b : ℝ}

def Short (x y : Site n) (u cap : ℝ) : Prop :=
  ∃ (P : Stream n) (f : Surface n), IntegerFlow P ∧
    (∀ w, source w P = unitAt x w - unitAt y w) ∧ Ray.energy (P + rot n f) ≤ u ∧ ∀ e, |P e| ≤ cap

theorem Short.reverse (h : Short x y u a) : Short y x u a := by
  obtain ⟨P,f,hp,hs,he,ha⟩ := h
  refine ⟨-P,-f,?_,fun w => ?_,?_,fun e => by simpa using ha e⟩
  · intro e
    obtain ⟨k,hk⟩ := hp e
    exact ⟨-k,by simp [hk]⟩
  · rw [map_neg,hs,neg_sub]
  rwa [map_neg,← neg_add,Ray.energy,show (∑ i, (-(P+rot n f)) i ^ 2) =
    Ray.energy (P+rot n f) by simp only [Ray.energy,Pi.neg_apply,neg_sq]]

theorem Short.translate (h : Short x y u a) (z : Site n) : Short (x+z) (y+z) u a := by
  obtain ⟨P,f,hp,hs,he,ha⟩ := h
  refine ⟨slide z P,slideH z f,fun e => hp _,fun w => ?_,?_,fun e => ha _⟩
  · rw [slide_source,hs]
    simp only [unitAt,sub_eq_iff_eq_add]
  rw [← slide_rot]
  exact (slide_energy z (P + rot n f)).le.trans he

theorem Short.reflect (h : Short x y u a) : Short x.swap y.swap u a := by
  obtain ⟨P,f,hp,hs,he,ha⟩ := h
  refine ⟨flip P,flipH f,fun e => hp _,fun w => ?_,?_,fun e => ha _⟩
  · rw [flip_source,hs]
    simp only [unitAt,Prod.swap_eq_iff_eq_swap]
  rw [← flip_rot]
  exact (flip_energy (P + rot n f)).le.trans he

theorem Short.join (h : Short x y u a) (k : Short y z t b) : Short x z (2*u+2*t) (a+b) := by
  obtain ⟨P,f,hp,hs,he,ha⟩ := h
  obtain ⟨Q,g,hq,hr,hv,hb⟩ := k
  refine ⟨P+Q,f+g,?_,fun w => ?_,?_,fun e => (abs_add_le ..).trans (add_le_add (ha e) (hb e))⟩
  · intro e
    obtain ⟨a,ha⟩ := hp e
    obtain ⟨b,hb⟩ := hq e
    exact ⟨a+b,by simp [ha,hb]⟩
  · rw [map_add,hs,hr]
    ring
  rw [map_add,add_add_add_comm]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)))
  rw [Ray.energy,Ray.energy,Ray.energy,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [Pi.add_apply]
  nlinarith [sq_nonneg ((P+rot n f) e - (Q+rot n g) e)]

end AH.Park
