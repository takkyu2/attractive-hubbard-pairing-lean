module

public import Pairing.Visible
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total variation cost of replacing the positive sweep by signed Euler terms -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Census
open GibbsTrace Records

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  (δ : I → X) (t U μ β : ℝ) (i : I)

theorem free_expand (u : ℝ) :
    raw δ t U μ β u none = 1 + u •
      (oneColor δ t (μ+U/2) β ⊗ₖ 1 + 1 ⊗ₖ oneColor δ t (μ+U/2) β -
        (β*U/2*Fintype.card X) • (1 : Op X)) := by
  rw [raw,Wire.stepM,← smul_smul,smul_neg,← neg_smul,← pin_generator]
  simp only [generator,sealAt]
  module

theorem comparison :
    ∃ b : ℝ, 0 ≤ b ∧
      Tendsto (fun N : ℕ => (N:ℝ) * ∑ j, ‖Sweep.combined δ t U μ β i (dt N) j -
        raw δ t U μ β (dt N) j‖) atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, (∑ j, ‖Sweep.combined δ t U μ β i (dt N) j‖ ≤ 1+b/(N:ℝ)) ∧
        ∑ j, ‖raw δ t U μ β (dt N) j‖ ≤ 1+b/(N:ℝ) := by
  let F := Sweep.combined δ t U μ β i
  let G := raw δ t U μ β
  let M := oneColor δ t (μ+U/2) β
  let c : ℝ := β*U/2 * Fintype.card X
  let K := M ⊗ₖ 1 + 1 ⊗ₖ M + (-c) • (1 : Op X)
  let H (p : X × Bool) := (β*U/2) • sealAt p
  have hi := hasDerivAt_id' (0:ℝ)
  have h := Sweep.consistent δ t (μ+U/2) β i
  have h₁ : HasDerivAt (fun u => F u none) K 0 := by
    have he := (((hi.mul_const c).const_sub 1).fun_smul (kron_deriv h.base h.base))
    rw [h.init] at he
    simpa only [K,M,c,emptyL,zero_mul,sub_zero,one_smul,one_mul,one_kronecker_one,
      add_comm ((1 : Single X) ⊗ₖ oneColor δ t (μ+U/2) β)] using! he
  have h₂ : HasDerivAt (fun u => G u none) K 0 := by
    simp only [G,free_expand]
    simpa only [K,sub_eq_add_neg,neg_smul,one_smul] using! (hi.smul_const K).const_add (1 : Op X)
  have hf : F 0 none = 1 := by simp [F,Sweep.combined,Sweep.letters,switched,rates,h.init,emptyL]
  have hg : G 0 none = 1 := by simp [G,free_expand]
  have hp (u p) : F u (some p) = u • H p := by rw [smul_smul]; rfl
  have hp' (u p) : G u (some p) = u • H p := hp u p
  let b := (‖K‖+1) + ∑ p, ‖H p‖
  exact ⟨b,by unfold b; positivity,record_error h₁ hf h₂ hg (fun _ _ => rfl),
    (tape_norm h₁ hf hp).and (tape_norm h₂ hg hp')⟩

end AH.Census
