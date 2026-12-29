module

public import Pairing.ArcLimit
public import Pairing.CutTime
public import Pairing.Pressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential decay of correlations carrying spin imbalance -/

@[expose] public section
noncomputable section
open Classical Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.Wire
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {s : ℝ}

def timeGap (β U s : ℝ) (N : ℕ) :=
  dt N * β * U / 4 / 2 * min ((early s N:ℝ)+1) ((late s N:ℝ)+1)

theorem gap_limit (hs : s ∈ Set.Icc (0:ℝ) 1) (β U : ℝ) :
    Tendsto (timeGap β U s) atTop (𝓝 (β*U/8 * min s (1-s))) := by
  have he := (((early_limit hs).add dt_zero).min ((late_limit hs).add dt_zero)).const_mul (β*U/8)
  rw [add_zero,add_zero] at he
  apply he.congr
  intro N
  have hdt : 0 ≤ dt N := by unfold dt; positivity
  have hm := min_mul_of_nonneg ((early s N:ℝ)+1) ((late s N:ℝ)+1) hdt
  rw [add_mul,add_mul,one_mul] at hm
  rw [timeGap,← hm]
  ring

def meshPair (H A B : SqR ι) (β s : ℝ) (N : ℕ) :=
  A * (stepM H (dt N*β))^(early s N) * (B * (stepM H (dt N*β))^(late s N))

theorem mesh_limit (hs : s ∈ Set.Icc (0:ℝ) 1) (H A B : SqR ι) (β : ℝ) :
    Tendsto (fun N => |(meshPair H A B β s N).trace|) atTop
      (𝓝 |(bridge ((-β) • H) B ((-β) • H) s * A).trace|) := by
  have hk : ∀ᶠ N in atTop, early s N ≤ N := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with N h
    have := early_split hs h
    omega
  have hl : ∀ᶠ N in atTop, late s N ≤ N := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with N h
    have := early_split hs h
    omega
  have he := ((partial_thermal H β hk (early_limit hs)).const_mul A).mul
    ((partial_thermal H β hl (late_limit hs)).const_mul B)
  have ht := ((continuous_id.matrix_trace.tendsto _).comp he).abs
  rw [trace_mul_comm,bridge]
  simpa only [Function.comp_def,id_eq,meshPair,thermal,mul_assoc,smul_smul,mul_neg] using! ht

theorem even_mesh : Tendsto (fun i : ℕ => side (i+i)) atTop atTop :=
  tendsto_atTop_mono (fun i => by simp only [id_eq,side]; omega) tendsto_id

variable {X W I : Type} [Fintype X] [Fintype I] [Fintype W] [AddCommGroup X]
  {sink source : W → X} {v : X → ℝ} {t U μ β D : ℝ} {δ : I → X} {A B : Op X}

theorem imbalance (hδ : Simple δ) (ht : 0 < t) (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)
    (hc : 1024 * Fintype.card I * t ≤ U) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hi : Function.Injective sink) (hj : Function.Injective source)
    (ha : Bound A 1) (hb : Bound B 1)
    (hq : ∀ z, Shift (spin z) A (indicator sink z))
    (hq' : ∀ z, Shift (spin z) B (-indicator source z))
    (hv : ∀ x j, v (near δ x j) - v x ≤ Real.log 2)
    (hD : ∀ i, v (source i) - v (sink i) ≤ -D) :
    |(bridge ((-β) • H δ t U μ) B ((-β) • H δ t U μ) s * A).trace| ≤
      32*Z δ t U μ β * (Real.exp (-(D + β*U/8 * min s (1-s))))^(Fintype.card W) *
        2^(Fintype.card W) := by
  have hl := mesh_limit hs (H δ t U μ) A B β
  have hr := ((((gap_limit hs β U).const_add D).neg.rexp.pow (Fintype.card W)).const_mul
    (32*Z δ t U μ β)).mul_const (2^(Fintype.card W))
  apply le_of_tendsto_of_tendsto (hl.comp even_mesh) (hr.comp even_mesh)
  filter_upwards [even_mesh.eventually (eventual_euler W hδ ht hU hμ hβ hc)] with i he
  let N := side (i+i)
  have hg := early_split hs (n := side (i+i)) (by unfold side; omega)
  have hf : side (i+i) = i+2+(i+2) := by unfold side; omega
  have ha' : 0 ≤ dt N * β * U / 4 := by unfold dt; positivity
  have hu := he (i+i) (i+2) (timed hg hi hj) A B (timeTilt v (dt N * β * U/4))
    (D + timeGap β U s N) rfl hf ⟨hq,hq',ha,hb⟩ (time_smooth ha' hv) (time_gap hg hi hj hD)
  rw [raw_split] at hu
  exact hu

end AH.Wire
