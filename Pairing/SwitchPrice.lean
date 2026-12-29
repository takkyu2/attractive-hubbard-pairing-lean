module

public import Pairing.DeterminantLimit
public import Pairing.Intact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform absolute estimates for the sweep, with arbitrary insertion times -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wire Wire.Many

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I)

def combined (u : ℝ) (p : Mark X) : Op X :=
  let M := (letters δ t U μ β i u p).val
  rates (β*U/2) (β*U/2*Fintype.card X) u p • (M ⊗ₖ M)

theorem branch_bound :
    ∃ b : ℝ, 0 ≤ b ∧
      Tendsto (fun N : ℕ => (N:ℝ) * ∑ j, ‖combined δ t U μ β i (dt N) j -
        ordinary δ t U μ β (dt N) j‖) atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, (∑ j, ‖combined δ t U μ β i (dt N) j‖ ≤ 1+b/(N:ℝ)) ∧
        ∑ j, ‖ordinary δ t U μ β (dt N) j‖ ≤ 1+b/(N:ℝ) := by
  let F := combined δ t U μ β i
  let G := ordinary δ t U μ β
  let M := oneColor δ t (μ+U/2) β
  let c : ℝ := β*U/2 * Fintype.card X
  let K := M ⊗ₖ 1 + 1 ⊗ₖ M + (-c) • (1 : Op X)
  let H (p : X × Bool) := (β*U/2) • (Records.pin p ⊗ₖ Records.pin p)
  have hi := hasDerivAt_id' (0:ℝ)
  have h := consistent δ t (μ+U/2) β i
  have h₁ : HasDerivAt (fun u => F u none) K 0 := by
    have e := (((hi.mul_const c).const_sub 1).fun_smul (kron_deriv h.base h.base))
    rw [h.init] at e
    simpa only [K,M,c,emptyL,zero_mul,sub_zero,one_smul,one_mul,one_kronecker_one,
      add_comm ((1 : Single X) ⊗ₖ oneColor δ t (μ+U/2) β)] using! e
  have h₂ : HasDerivAt (fun u => G u none) K 0 := by
    simp only [G,ordinary,bare_step]
    have hk : HasDerivAt (fun u : ℝ => 1 + u • (M ⊗ₖ 1 + 1 ⊗ₖ M)) (M ⊗ₖ 1 + 1 ⊗ₖ M) 0 := by
      simpa only [one_smul] using! ((hi.smul_const (M ⊗ₖ 1 + 1 ⊗ₖ M)).const_add (1 : Op X))
    simpa only [K,M,factor0,c,zero_mul,zero_smul,add_zero,sub_zero,one_smul,one_mul] using!
      (((hi.mul_const c).const_sub 1).fun_smul hk)
  have hf : F 0 none = 1 := by
    simp [F,combined,letters,switched,rates,h.init,emptyL]
  have hg : G 0 none = 1 := by simp [G,ordinary,factor0,stepM]
  have hp (u p) : F u (some p) = u • H p := by rw [smul_smul]; rfl
  have hp' (u p) : G u (some p) = u • H p := hp u p
  let b := (‖K‖+1) + ∑ p, ‖H p‖
  have ht := record_error h₁ hf h₂ hg (fun _ _ => rfl)
  exact ⟨b,by unfold b; positivity,ht,(tape_norm h₁ hf hp).and (tape_norm h₂ hg hp')⟩


theorem extra_zero (C : ℝ) :
    Tendsto (fun n => extra (combined δ t U μ β i (dt n)) C) atTop (𝓝 0) := by
  have he (p : Mark X) :
      Tendsto (fun n => combined δ t U μ β i (dt n) p) atTop (𝓝 (blank p)) := by
    have hv : Tendsto (fun u => combined δ t U μ β i u p) (𝓝 0) (𝓝 (blank p)) := by
      cases p
      · have h := consistent δ t (μ+U/2) β i
        have k := kron_deriv h.base h.base
        have hr := (((hasDerivAt_id' (0:ℝ)).mul_const
          (β*U/2*Fintype.card X)).const_sub 1).fun_smul k
        simpa only [h.init,emptyL,zero_mul,sub_zero,one_smul,one_kronecker_one,
          blank,ite_true] using! hr.continuousAt.tendsto
      rename_i p
      have hr := ((hasDerivAt_id' (0:ℝ)).mul_const (β*U/2)).smul_const
        (Records.pin p ⊗ₖ Records.pin p)
      simpa only [zero_mul,zero_smul,blank,reduceCtorEq,ite_false] using! hr.continuousAt.tendsto
    exact hv.comp dt_zero
  have h := tendsto_finsetSum (s := univ)
    (fun p _ => ((he p).sub_const (blank p)).norm)
  simpa only [sub_self,norm_zero,sum_const_zero,zero_mul,extra] using! h.mul_const C

variable {δ t U β} {C R : ℝ}

theorem uniform (hC : 1 ≤ C) (W : Type) [Fintype W] (l : ℕ) (hs : Simple δ)
    (ht : 0 < t) (hU : 0 < U) (μ : ℝ) (hβ : 0 < β) (hR : 0 < R)
    (hc : 512*Fintype.card I*t*R ≤ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (r : Rays n X W) (M : Finset (Coord n)) (A : Coord n → Op X)
      (p : Node n X → ℝ), N = side n → side n = m+m → Setup r M → M.card ≤ l →
      (∀ k ∈ M, ‖A k‖ ≤ C) → (∀ k ∈ M, ∀ z, Shift (spin z) (A k) (delta r (k,z))) →
      (∀ k ∈ M, UnitCross (A k)) → Smooth δ p (dt N * β * U/4) R →
      full M A (combined δ t U μ β i (dt N)) ≤ 4^M.card * (2*Z δ t U μ β) *
        (∏ i, Real.exp (p (arrive r i) - p (depart r i))) * 2^(Fintype.card W) + ε := by
  obtain ⟨b,hb,he,hf⟩ := branch_bound δ t U μ β i
  have hu := (he.add ((extra_zero δ t U μ β i C).const_mul (l:ℝ))).mul_const (traceNorm (Fock X) * (Real.exp b * C^l))
  simp only [mul_zero,add_zero,zero_mul] at hu
  filter_upwards [eventual_bound W hs ht hU μ hβ hR hc,hf,
    hu.eventually (ge_mem_nhds hε)] with N ho hv hd n m r M A p hn hm hr hl ha hq hA hsm
  subst N
  exact (full_error M A hb hC ha hl hv.1 hv.2).trans
    (add_le_add (ho n m r M A p rfl hm hr hq hA hsm) hd)

end AH.Sweep
