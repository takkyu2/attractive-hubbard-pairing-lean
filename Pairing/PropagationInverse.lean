module

public import Pairing.PropagationCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Invertibility and a weighted trace estimate for the differentiated perturbation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {X ι κ σ τ : Type} {r : ι → X} {c : κ → X} {u : σ → X}
namespace Gauge
variable (g : Gauge X) [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem lift_sub (r : ι → X) (c : κ → X) (A D : Matrix ι κ ℝ) :
    Controls (g.lift r c (A-D)) (g.lift r c A + g.lift r c D) := by
  apply (g.lift_nn r c (A-D)).mono
  intro i j
  simp only [lift,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub ..) (g.pos ..)

omit [Fintype ι] in
theorem lift_one (r : ι → X) : g.lift r r 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [lift,Matrix.one_apply,h,g.refl]

variable {g} {A B D W : SqR ι}

omit [Fintype ι] [DecidableEq ι] in
theorem lift_scale {M P : Matrix ι κ ℝ} (h : Controls (g.lift r c (M : Matrix ι κ ℝ)) P)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Controls (g.lift r c (s • M)) P := by
  have he : g.lift r c (s • M) = s • g.lift r c M := by
    ext i j
    simp only [lift,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hs.1,mul_assoc]
  rw [he]
  exact h.scale (by rw [abs_of_nonneg hs.1]; exact hs.2)

theorem inv (h : Controls (g.lift r r A) B) (hw : Resolves B W) :
    Controls (g.lift r r (1+A)⁻¹) W := by
  let F := (1+A)⁻¹
  have he : F + A * F = 1 := by
    simpa only [F,Matrix.add_mul,one_mul] using
      Matrix.mul_nonsing_inv (1+A) (hw.unit ((g.raw r r A).chain h))
  have hh := g.lift_sub r r 1 (A*F)
  rw [← eq_sub_of_add_eq he,g.lift_one] at hh
  have hh' := hh.chain (Controls.one.add (lift_mul h (g.lift_nn r r F)))
  apply (g.lift_nn r r F).mono
  intro i j
  apply sub_nonpos.mp
  refine hw.contract h.pos (fun k => g.lift r r F k j - W k j) ?_ i
  intro k
  have hu := sub_le_sub ((le_abs_self _).trans (hh' k j)) (hw.more k j)
  simpa only [Matrix.add_apply,Matrix.mul_apply,add_sub_add_left_eq_sub,
    mul_sub,sum_sub_distrib] using hu

theorem estimate {E : SqR ι} (h : Controls (g.lift r r A) B) (hw : Resolves B W)
    (he : ∀ z, g.Pays r (g.atCut z r r A D) E z) :
    |observe (1+A) D| * g.save ≤ (W*E*W).trace := by
  have hs (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : (along A s).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (hw.unit ((g.raw r r (s • A)).chain (lift_scale h hs)))
  obtain ⟨s,ht,hf⟩ := mean A D hs
  have hi := Set.Ioo_subset_Icc_self ht
  have hh := inv (lift_scale h hi) hw
  rw [hf,Matrix.trace,Matrix.trace]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) g.nn).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hp := (((he (r i)).before ((g.raw r r (1+s • A)⁻¹).chain hh)).after hh) i i
  rw [g.refl,mul_one] at hp
  rw [Matrix.diag_apply,cancel ht.1.ne' (hs s hi) D (g.q (r i) ∘ r) i]
  exact hp

end Gauge
end AH.Wick.Flux
