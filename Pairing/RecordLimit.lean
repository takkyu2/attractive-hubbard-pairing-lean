module

public import Pairing.Tapes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Absolute first moments of the spin-changing insertions in Gaussian records -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace Wire

variable {X I W : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ)

def exactStep (u : ℝ) : Mark X → Op X
  | none => factor0 X U β u • (exp (u • oneColor δ t (μ+U/2) β) ⊗ₖ
      exp (u • oneColor δ t (μ+U/2) β))
  | some p => (u*(β*U/2)) • (pin p ⊗ₖ pin p)

theorem branch_bound :
    ∃ b : ℝ, 0 ≤ b ∧
      Tendsto (fun N : ℕ => (N:ℝ) * ∑ i, ‖exactStep δ t U μ β (dt N) i -
        ordinary δ t U μ β (dt N) i‖) atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, (∑ i, ‖exactStep δ t U μ β (dt N) i‖ ≤ 1+b/(N:ℝ)) ∧
        ∑ i, ‖ordinary δ t U μ β (dt N) i‖ ≤ 1+b/(N:ℝ) := by
  let F := exactStep δ t U μ β
  let G := ordinary δ t U μ β
  let M := oneColor δ t (μ+U/2) β
  let c : ℝ := β*U/2 * Fintype.card X
  let K := M ⊗ₖ 1 + 1 ⊗ₖ M + (-c) • (1 : Op X)
  let H (p : X × Bool) := (β*U/2) • (pin p ⊗ₖ pin p)
  have hi := hasDerivAt_id' (0:ℝ)
  have h : HasDerivAt (fun u : ℝ => exp (u • M)) M 0 := by
    simpa using! hasDerivAt_exp_smul_const M (0:ℝ)
  have h₁ : HasDerivAt (fun u => F u none) K 0 := by
    simpa only [F,K,M,exactStep,factor0,c,zero_mul,zero_smul,exp_zero,sub_zero,one_smul,
      one_mul,one_kronecker_one,add_comm ((1 : Single X) ⊗ₖ oneColor δ t (μ+U/2) β)] using!
      (((hi.mul_const c).const_sub 1).fun_smul (kron_deriv h h))
  have h₂ : HasDerivAt (fun u => G u none) K 0 := by
    simp only [G,ordinary,bare_step]
    have hk : HasDerivAt (fun u : ℝ => 1 + u • (M ⊗ₖ 1 + 1 ⊗ₖ M)) (M ⊗ₖ 1 + 1 ⊗ₖ M) 0 := by
      simpa only [one_smul] using! ((hi.smul_const (M ⊗ₖ 1 + 1 ⊗ₖ M)).const_add (1 : Op X))
    simpa only [K,M,factor0,c,zero_mul,zero_smul,add_zero,sub_zero,one_smul,one_mul] using!
      (((hi.mul_const c).const_sub 1).fun_smul hk)
  have hf : F 0 none = 1 := by simp [F,exactStep,factor0]
  have hg : G 0 none = 1 := by simp [G,ordinary,factor0,stepM]
  have hp (u p) : F u (some p) = u • H p := by rw [smul_smul]; rfl
  have hp' (u p) : G u (some p) = u • H p := hp u p
  let b := (‖K‖+1) + ∑ p, ‖H p‖
  have ht := record_error h₁ hf h₂ hg (fun _ _ => rfl)
  exact ⟨b,by unfold b; positivity,ht,(tape_norm h₁ hf hp).and (tape_norm h₂ hg hp')⟩

theorem total_continuity (A B : Op X) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, ∀ n, N = side n → ∀ r : Wire.Pins n X W,
        aggregate r A B (exactStep δ t U μ β (dt N)) ≤
          absolute r A B δ t U μ β (dt N) + d N := by
  obtain ⟨b,hb,ht,he⟩ := branch_bound δ t U μ β
  have hu := ht.mul_const (traceNorm (Fock X) * (Real.exp b * ((1+‖A‖)*(1+‖B‖))))
  rw [zero_mul] at hu
  refine ⟨_,hu,?_⟩
  filter_upwards [he] with N hh n hn r
  subst N
  exact total_error r A B hb hh.1 hh.2

variable [Fintype W] {δ t U μ β}
  {s D : ℝ} {A B : Op X} {sink source : W → X} {v : X → ℝ}

def cuts (hs : s ∈ Set.Icc (0:ℝ) 1) (hi : Function.Injective sink)
    (hj : Function.Injective source) (i : ℕ) : Wire.Pins (i+i) X W :=
  timed (early_split hs (n := side (i+i)) (by unfold side; omega)) hi hj

theorem pin_imbalance (hδ : Simple δ) (ht : 0 < t) (hU : 0 < U) (μ : ℝ) (hβ : 0 < β)
    (hc : 1024 * Fintype.card I * t ≤ U) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hi : Function.Injective sink) (hj : Function.Injective source)
    (ha : Bound A 1) (hb : Bound B 1) (ha' : UnitCross A) (hb' : UnitCross B)
    (hq : ∀ z, Shift (spin z) A (indicator sink z))
    (hq' : ∀ z, Shift (spin z) B (-indicator source z))
    (hv : ∀ x j, v (near δ x j) - v x ≤ Real.log 2)
    (hD : ∀ i, v (source i) - v (sink i) ≤ -D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, aggregate (cuts hs hi hj i) A B (exactStep δ t U μ β (dt (side (i+i)))) ≤
      32*Z δ t U μ β * (Real.exp (-(D + β*U/8 * min s (1-s))))^(Fintype.card W) *
        2^(Fintype.card W) + ε := by
  obtain ⟨d,hd,he⟩ := total_continuity (W := W) δ t U μ β A B
  have hr := (((((gap_limit hs β U).const_add D).neg.rexp.pow (Fintype.card W)).const_mul
    (32*Z δ t U μ β)).mul_const (2^(Fintype.card W))).add hd
  rw [add_zero] at hr
  filter_upwards [even_mesh.eventually (eventual_tape W hδ ht hU μ hβ hc),
    even_mesh.eventually he,even_mesh.eventually (hr.eventually (ge_mem_nhds
      (lt_add_of_pos_right _ hε)))] with i h₁ h₂ h₃
  let N := side (i+i)
  have hg := early_split hs (n := side (i+i)) (by unfold side; omega)
  have hf : side (i+i) = i+2+(i+2) := by unfold side; omega
  have ha₀ : 0 ≤ dt N * β * U / 4 := by unfold dt; positivity
  have hu := h₁ (i+i) (i+2) (cuts hs hi hj i) A B (timeTilt v (dt N * β * U / 4))
    (D + timeGap β U s N) rfl hf ⟨hq,hq',ha,hb⟩ ha' hb' (time_smooth ha₀ hv) (time_gap hg hi hj hD)
  exact (h₂ _ rfl _).trans ((add_le_add hu le_rfl).trans h₃)

end AH.Records
