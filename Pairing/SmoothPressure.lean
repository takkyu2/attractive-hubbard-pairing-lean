module

public import Pairing.LocalHops
public import Pairing.Smooth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A density-sensitive pressure bound for the smoothed gauge -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH.Block
open GibbsTrace Spectral

variable {X Y : Type} [Fintype X] [AddCommGroup X] [Fintype Y]
  {t U ν β M : ℝ} (δ : Bool → X)

theorem arc_mass (B : Op X) (β : ℝ) (ht : 0 < t) (a : Arc X Bool) :
    t * ev B β (bond δ a) ≤ mass δ B β t (dst δ a) := by
  rw [bond,ev_add]
  exact (le_abs_self _).trans ((transfer_le B β ht (dst δ a) (src δ a)).trans (by
    have e : src δ a = near δ (dst δ a) (a.1.2,!a.2) := by
      rcases a with ⟨⟨z,i⟩,b⟩
      cases b <;> simp [src,dst,near,offset]
    rw [e]
    exact single_le_sum (f := fun j => activityEV B β t (dst δ a) (near δ (dst δ a) j))
      (fun j _ => by unfold activityEV; positivity) (mem_univ _)))

theorem tilt_mass (B : Op X) (β : ℝ) (ht : 0 < t) (v : X → ℝ)
    (hv : ∀ a, |grad δ v a| ≤ 1) :
    t * ev B β (tiltCost δ v) ≤
      ∑ a, mass δ B β t (dst δ a) * grad δ v a ^ 2 := by
  rw [tiltCost,walk,ev_sum,Finset.mul_sum]
  apply sum_le_sum
  intro a _
  rw [ev_smul,mul_left_comm,mul_comm (mass ..)]
  exact (mul_le_mul_of_nonneg_left (arc_mass δ B β ht a)
    (sub_nonneg.mpr (Real.one_le_cosh _))).trans (mul_le_mul_of_nonneg_right
      (Planar.cosh_loss (hv a)) (mass_nn δ B β ht _))

omit [Fintype X] in
theorem flat_boost (v : X → ℝ) (hv : ∀ a, |grad δ v a| ≤ ν) (hn : ν ≤ 1) :
    Flat ν (boosted δ v) := by
  refine ⟨boosted_rev δ v,fun a => ?_⟩
  rw [boosted,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
  apply (Planar.cosh_loss ((hv a).trans hn)).trans
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hv a) _

theorem double_dirichlet (v : X → ℝ) : Dirichlet δ (v+v) = 4*Dirichlet δ v := by
  rw [Dirichlet,Dirichlet,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [grad,Pi.add_apply]; ring

variable [AddCommGroup Y] {ε : Bool → Y} (e : Y → X) {η : Y → Dir Bool → ℝ}
  {L : ℕ} [NeZero L] (h : Region t U ν β) (g : Grid ε L)
  (b : ∀ z, Fit δ ε (fun i => z+e i) η) (hl : Real.sqrt (1/ν) ≤ L)
  (hs : Simple δ) (ht : surface η ≤ 8*ν^2*(Fintype.card Y:ℝ))
  (hm : 1 ≤ M) (hc : cap L ≤ 24*M)

local notation "d" => Fintype.card Bool
local notation "m" => chem d t U ν
local notation "J" => scale t U
local notation "V" => (Fintype.card Y:ℝ)
include h g b hl hs ht hm hc in
theorem smooth_pressure (v : X → ℝ) (hv : ∀ a, |grad δ (v+v) a| ≤ ν) :
    modified δ t U m β (smooth e v + smooth e v) ≤
      Real.exp (400000000*(β*J)*(ν*M)*Dirichlet δ v) * Z δ t U m β := by
  have ee : smooth e v + smooth e v = smooth e (v+v) := by
    funext x
    simp only [smooth,Pi.add_apply,sum_add_distrib,add_div]
  rw [ee]
  let u := smooth e (v+v)
  let B := electric δ t U m (boosted δ u)
  have hu : ∀ a, |grad δ u a| ≤ ν := smooth_small δ e (v+v) hv
  have hw := flat_boost δ u hu h.one
  have hb := (cold2 h).hβ
  have hd (z : X) : (∑ i, mass δ B β t (z+e i)) ≤ 100000000 * J * (ν*M) * V :=
    local_kinetic hs (b z) h hw g hl ht hm hc
  apply total_comparison (H_symm δ t U m) (electric_symm δ t U m hw.even) hb
  rw [electric_cost δ u,ev_smul]
  have he := (tilt_mass δ B β h.ht u (fun a => (hu a).trans h.one)).trans
    (weighted δ e (v+v) _ (mass_nn δ B β h.ht) hd)
  rw [double_dirichlet] at he
  exact (mul_le_mul_of_nonneg_left he hb.le).trans_eq (by ring)

variable {n : ℕ} {K : ℝ}

theorem seam_rate (h : Region t U ν β) (hk : 4 ≤ K) :
    surface (Y := Plane (index K ν)) seam ≤ 8*ν^2*(Fintype.card (Plane (index K ν)):ℝ) := by
  rw [surface,seam_total,card_plane,Nat.cast_pow]
  have he := width_scale h.hν hk
  unfold width0 at he
  linarith only [mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg (α := ℝ) (side (index K ν)))]

theorem patch_pressure (h : Region t U ν β) (hk : 4 ≤ K) (hw : width0 K ν ≤ side n)
    (v : Plane n → ℝ) (hv : ∀ a, |grad (square n) (v+v) a| ≤ ν) :
    modified (square n) t U (chem 2 t U ν) β
      (smooth (lift n (l := index K ν)) v + smooth (lift n (l := index K ν)) v) ≤
      Real.exp (400000000*(β*J)*target K ν*Dirichlet (square n) v) *
        Z (square n) t U (chem 2 t U ν) β := by
  have hm := one_le_logCell hk h.hν h.one
  have hc : cap (width0 K ν) ≤ 24*logCell K ν := by
    unfold cap
    linarith only [width_log h.hν h.one hk,hm]
  have he := smooth_pressure (square n) (lift n) h (plane (index K ν))
    (fun z => fit_patch hw z) (width_thermal h.hν h.one hk) (simple_square n)
    (seam_rate h hk) hm hc v hv
  rw [Fintype.card_bool] at he
  exact he

end AH.Block
