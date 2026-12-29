module

public import Pairing.FreeEnergy
public import Pairing.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Dimension-dependent dilute density upper bounds -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace Spectral

private theorem absorb {ν M p n R w : ℝ} {d : ℕ} (hd : d = 2 ∨ d = 3)
    (hv : 0 < ν) (hm : 1 ≤ M) (hw : 0 < w) (hp : 0 ≤ p)
    (h1 : 1 ≤ 65536 * (ν*M) * w^d) (h2 : 8192 * (ν*M) * w^d ≤ 1)
    (hr : R ≤ 24 * M)
    (he : p ≤ 4 * ν * n + 1027 * ν ^ 2)
    (ha : n ≤ 4 / w^d + 4 * R * (2*w)^d * p) :
    n ≤ 525000 * (ν*M) := by
  have h3 : 4 / w^d ≤ 262144 * (ν*M) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1]
  have h4 : 4 * R * (2*w)^d ≤ 1 / (8*ν) := by
    rw [le_div_iff₀ (by positivity),mul_pow]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) (by positivity)).trans
    rcases hd with rfl|rfl <;> linarith only [h2]
  have ha' := ha.trans (add_le_add h3 (mul_le_mul_of_nonneg_right h4 hp))
  rw [div_mul_eq_mul_div,one_mul,← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at ha'
  apply le_of_mul_le_mul_left _ hv
  linarith only [ha',he,mul_le_mul_of_nonneg_left hm (sq_nonneg ν),sq_nonneg ν]

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] {δ : I → X}
  {t U ν β : ℝ} {L : ℕ} [NeZero L]

theorem density_bound (g : Grid δ L) (hs : Simple δ)
    (hd : Fintype.card I = 2 ∨ Fintype.card I = 3)
    (w : Window t U ν β) (hw : Real.sqrt (1/ν) ≤ L) (hb : 2 ≤ ν * (β * scale t U))
    {M : ℝ} (hm : 1 ≤ M)
    (hr : ∀ q : ℕ, [NeZero q] → 8192 * (ν*M) * (q:ℝ)^Fintype.card I ≤ 1 →
       resistance I (2*q) ≤ 24*M) :
    density δ t U (chem (Fintype.card I) t U ν) β ≤ 525000 * (ν*M) := by
  by_cases hu : 8192 * (ν*M) ≤ 1
  · obtain ⟨q,hq,hL,h1,h2⟩ := choose_width hd w.hν hw hm hu
    have : NeZero q := ⟨by omega⟩
    have hp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
    exact absorb hd w.hν hm hp (perSite_nonneg ..) h1 h2 (hr q h2)
      (sharp_budget g hs hd w hw hb) (density_box g hs (w.cold hd) hL)
  exact (density_lt_two ..).le.trans (by linarith only [hu])

theorem cubic_density_upper (l : ℕ) (w : Window t U ν β)
    (hw : Real.sqrt (1/ν) ≤ side l) (hb : 2 ≤ ν * (β * scale t U)) :
    density (cubic l) t U (chem 3 t U ν) β ≤ 525000 * ν := by
  have hd := Fintype.card_fin 3
  simpa only [hd,mul_one] using density_bound (cube l) (simple_cubic l)
    (.inr hd) w hw hb le_rfl (fun q _ _ => by rw [mul_one]; exact cap_three _ _ hd)

theorem planar_density_upper (l : ℕ) (w : Window t U ν β)
    (hw : Real.sqrt (1/ν) ≤ side l) (hb : 2 ≤ ν * (β * scale t U)) {K : ℝ} (hk : 4 ≤ K) :
    density (square l) t U (chem 2 t U ν) β ≤ 525000 * target K ν := by
  have hd := Fintype.card_bool
  have hv := w.hν
  have hm := one_le_logCell hk hv (by linarith only [w.tiny])
  have hr (q : ℕ) [NeZero q] (he : 8192 * (ν*logCell K ν) * (q:ℝ)^Fintype.card Bool ≤ 1) :
      resistance Bool (2*q) ≤ 24 * logCell K ν := by
    rw [hd] at he
    have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
    have h : ((2*q:ℕ):ℝ) ≤ (cell K ν:ℝ) := by
      apply le_trans _ (Nat.le_ceil _)
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hv)]
      apply le_trans _ hk
      push_cast
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow,Real.sq_sqrt hv.le]
      linarith only [he,mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ν*(q:ℝ)^2)]
    apply (cap_two _ _ hd).trans
    have he' := Real.log_le_log (by push_cast; positivity) h
    unfold logCell at hm ⊢
    linarith only [he',hm]
  simpa only [hd,target] using density_bound (plane l) (simple_square l)
    (.inl hd) w hw hb hm hr

end AH
