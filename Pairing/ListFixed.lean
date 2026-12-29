module

public import Pairing.ListSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the number of candidates before any volume or specified endpoints -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

open Cubic
variable {n k K : ℕ} {q : ℝ} {I : Type} [Fintype I]
  {a b : Cell n} {loc : I → Cell n} {cost : I → ℕ} {marks : Ω → Finset I}
  {L : Plan Link.src Link.dst (pins3 a b) η J} {x : Ω → L.Out}

theorem low_threshold {η v : ℝ} (hη : 0 < η) (hv : 0 < v) (T : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ H ≥ B, Low.price η H T ≤ v := by
  obtain ⟨B,hb⟩ := exists_nat_gt ((T - Real.log v)/(η/2))
  have hh := (div_lt_iff₀ (by positivity : 0 < η/2)).mp hb
  refine ⟨B+1,by positivity,fun H he => ?_⟩
  rw [Low.price,← Real.le_log_iff_exp_le hv]
  linarith [mul_le_mul_of_nonneg_left he hη.le]

theorem prices3 (hη : 0 < η) (K : ℕ) :
    ∃ H B q k, 0 < H ∧ 0 < B ∧ Prices η K H B q k := by
  obtain ⟨q,k,hk⟩ := Cubic.scales
  have hp : 0 < penny K q := toll_pos _ _ (pow_pos hk.pos.1 _)
  have ht : 0 < ticket q := toll_pos _ _ (pow_pos hk.pos.1 _)
  obtain ⟨B,hb,hf⟩ := low_threshold hη (show 0 < ticket q/2 by positivity) ((k:ℝ)+1+2)
  obtain ⟨H,hH,hg⟩ := low_threshold hη (show 0 < penny K q ^ 2 by positivity) B
  obtain ⟨D,_,hd⟩ := low_threshold hη (by norm_num : (0:ℝ) < 1/16) 0
  refine ⟨max H D,B,q,k,hH.trans_le (le_max_left ..),hb,hk,?_,hg _ (le_max_left ..),?_⟩
  · linarith [hd (max H D) (le_max_right ..)]
  linarith [hf B le_rfl]

theorem Plan.Samples.three [Fintype Ω] (h : L.Samples μ x Z) (hz : 0 < Z)
    (hp : Prices η K H B q k) (hl : Labels loc cost K)
    (hv : ∀ o, Sheltered loc cost (marks o) (L.need H (L.before (x o))))
    (hg : Grants μ marks 1 (fun i => (penny K q ^ cost i)^2)) :
    Z ≤ 2178 * (L.openSum true + L.openSum false) :=
  h.cubic hz hp hl hv hg (with_pins hl hg hv hp.scale)

end AH.Label
