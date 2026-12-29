module

public import Pairing.Density
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel

/-! # Pair coherence on the scale of the inverse square root of doping -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace AH
open Spectral GibbsTrace

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
  (t U μ β : ℝ)
local notation "A" => H δ t U μ
local notation "p" => perSite δ t U μ β

def gap (x y : X) := rms A β (b x - b y)

theorem gap_energy (x y : X) :
    gap δ t U μ β x y ^ 2 = 2*G δ t U μ β x x - 2*G δ t U μ β x y := by
  have h : G δ t U μ β y y = G δ t U μ β x x := by
    rw [G_origin δ t U μ β y y,G_origin δ t U μ β x x,sub_self,sub_self]
  rw [gap,rms_sq (H_symm ..),← pairGrad,pairGrad_eq,← avg_ev,avg_sub,avg_add,avg_add,← G,
    ← G,← G,← G,h,G_symm δ t U μ β y x]
  ring

theorem gap_symm (x y : X) : gap δ t U μ β x y = gap δ t U μ β y x := by
  apply (sq_eq_sq₀ (rms_nonneg ..) (rms_nonneg ..)).mp
  rw [rms_sq (H_symm ..),rms_sq (H_symm ..),← pairGrad,pairGrad_symm]
  rfl

theorem gap_triangle (x y z : X) :
    gap δ t U μ β x z ≤ gap δ t U μ β x y + gap δ t U μ β y z := by
  simpa only [sub_add_sub_cancel,gap] using rms_add (H_symm δ t U μ) β (b x-b y) (b y-b z)

theorem straight_path (x : X) (i : I) (k : ℕ) :
    gap δ t U μ β x (x+k • δ i) ≤ k * Real.sqrt p := by
  induction k with
  | zero => simp [gap,rms,ev]
  | succ k ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul]
    exact (gap_triangle _ _ _ _ _ _ _ _).trans (add_le_add ih (rms_step ..))

variable {δ} {L : ℕ} [NeZero L] (g : Grid δ L)

def stride (i : I) (a : ZMod L) := g.lay (fun j => if j = i then a else 0)

omit [Fintype X] [Fintype I] in
theorem stride_eq (i : I) (a : ZMod L) : stride g i a = a.val • δ i := by
  have e : (fun j => if j = i then a else 0) = a.val • axis L i := by
    funext j
    by_cases h : j = i <;> simp [axis,h,nsmul_eq_mul]
  rw [stride,e,map_nsmul,g.along]

omit [Fintype X] [Fintype I] [NeZero L] in
theorem stride_neg (i : I) (a : ZMod L) : stride g i (-a) = -stride g i a := by
  rw [stride,stride,← map_neg]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

theorem gap_stride (x : X) (i : I) (a : ZMod L) :
    gap δ t U μ β x (x+stride g i a) ≤ (Spectral.dist a:ℝ) * Real.sqrt p := by
  rcases le_total a.val (L-a.val) with h|h
  · rw [Spectral.dist,min_eq_left h,stride_eq]; exact straight_path ..
  by_cases ha : a = 0
  · subst a; simp [stride_eq,Spectral.dist,gap,rms,ev]
  have : NeZero a := ⟨ha⟩
  have he := straight_path δ t U μ β (x+stride g i a) i (-a).val
  rw [← stride_eq g i (-a),stride_neg,add_neg_cancel_right,ZMod.val_neg_of_ne_zero] at he
  rw [gap_symm,Spectral.dist,min_eq_right h]
  exact he

theorem gap_sum (x : X) (z : Torus I L) (D : Finset I) :
    gap δ t U μ β x (x+∑ i ∈ D, stride g i (z i)) ≤
      D.card * (width z:ℝ) * Real.sqrt p := by
  induction D using Finset.induction_on with
  | empty => simp [gap,rms,ev]
  | @insert i D hi ih =>
    rw [sum_insert hi,add_comm (stride ..),← add_assoc,card_insert_of_notMem hi,Nat.cast_succ,
      add_mul,one_mul,add_mul]
    apply (gap_triangle δ t U μ β _ _ _).trans
    apply add_le_add ih
    apply (gap_stride t U μ β g _ _ _).trans
    gcongr
    exact le_sup (f := fun i => Spectral.dist (z i)) (mem_univ i)

theorem gap_radius (x y : X) :
    gap δ t U μ β x y ≤
      Fintype.card I * (width (g.lay.symm (y-x)):ℝ) * Real.sqrt p := by
  let z := g.lay.symm (y-x)
  have h := gap_sum t U μ β g x z univ
  have he : (∑ i, stride g i (z i)) = y-x := by
    simp only [stride,← map_sum]
    have e : (∑ i, fun j => if j = i then z i else 0) = z := by
      funext j; simp [Finset.sum_apply]
    rw [e]; exact g.lay.apply_symm_apply _
  rwa [card_univ,he,add_sub_cancel] at h

variable {t U β} {ν : ℝ}

theorem local_coherence (hs : Simple δ)
    (hd : Fintype.card I = 2 ∨ Fintype.card I = 3)
    (h : Region t U ν β) (hw : Real.sqrt (1/ν) ≤ L)
    (hn : ν / 1600000 ≤ density δ t U (chem (Fintype.card I) t U ν) β)
    (x y : X) (hr : 100000000000 * (width (g.lay.symm (y-x)):ℝ)^2 * ν ≤ 1) :
    density δ t U (chem (Fintype.card I) t U ν) β / 8 ≤
      G δ t U (chem (Fintype.card I) t U ν) β x y := by
  let m := chem (Fintype.card I) t U ν
  let n := density δ t U m β
  let R : ℝ := width (g.lay.symm (y-x))
  have hv := h.hν
  have hp : 0 < n := density_pos ..
  have he := pow_le_pow_left₀ (show 0 ≤ gap δ t U m β x y from rms_nonneg ..) (gap_radius t U m β g x y) 2
  rw [gap_energy,mul_pow,Real.sq_sqrt (perSite_nonneg ..),mul_pow] at he
  have hc : (Fintype.card I:ℝ)^2 ≤ 9 := by
    rcases hd with e|e <;> norm_num [e]
  have hg : (Fintype.card I:ℝ)^2 * R^2 * perSite δ t U m β ≤
      9 * R^2 * (1700000000 * ν * n) := by
    have hb := perSite_nonneg δ t U m β
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (relative_budget h g hs hd hw hn) hb (by positivity)
  have hi : 100000000000 * R^2 * ν * n ≤ n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hp.le
  have ho := on_site_lower δ hs.nz (h.window.cold hd) x
  change n/8 ≤ G δ t U m β x y
  change n/4 ≤ G δ t U m β x x at ho
  linarith only [he.trans hg,hi,ho,hp]

theorem width_plane {l : ℕ} (z : Plane l) :
    width ((plane l).lay.symm z) = R z := by
  have hu : (univ : Finset Bool) = {false,true} := by decide
  simp [width,hu,plane,Spectral.dist,R,rad]

theorem planar_coherence (l : ℕ) (h : Region t U ν β) (hw : Real.sqrt (1/ν) ≤ side l)
    {K : ℝ} (hk : 4 ≤ K) (hs : (K+1)^2*ν ≤ 1)
    (x y : Plane l) (hr : 100000000000 * (R (y-x):ℝ)^2 * ν ≤ 1) :
    target K ν / 12800000 ≤ G (square l) t U (chem 2 t U ν) β x y := by
  have e := (planar_density h l hw hk hs).1
  have hn : ν / 1600000 ≤ density (square l) t U (chem 2 t U ν) β := by
    apply le_trans _ e
    unfold target
    linarith only [mul_le_mul_of_nonneg_left (one_le_logCell hk h.hν h.one) h.hν.le]
  have h' := local_coherence (plane l) (simple_square l) (.inl Fintype.card_bool)
    h hw (by rwa [Fintype.card_bool]) x y (by rwa [width_plane])
  rw [Fintype.card_bool] at h'
  linarith only [h',e]

theorem cubic_coherence (l : ℕ) (h : Region t U ν β) (hw : Real.sqrt (1/ν) ≤ side l)
    (x y : Cube l) (hr : 100000000000 * (width (y-x):ℝ)^2 * ν ≤ 1) :
    ν / 12800000 ≤ G (cubic l) t U (chem 3 t U ν) β x y := by
  have e := (cubic_density h l hw).1
  have h' := local_coherence (cube l) (simple_cubic l) (.inr (Fintype.card_fin 3))
    h hw (by rwa [Fintype.card_fin]) x y hr
  rw [Fintype.card_fin] at h'
  linarith only [h',e]

end AH
