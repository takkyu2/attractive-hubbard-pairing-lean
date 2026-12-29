module

public import Pairing.Access
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous replacement with a cost per boundary label -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] {C H a : ℝ}
  {W : SqR Ω} {L : Matrix κ Ω ℝ} {R : Matrix Ω κ ℝ} {Q : SqR κ}

variable {ι σ τ : Type} [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {A : SqR ι} {B : Matrix ι κ ℝ} {D : SqR κ} {F : Matrix κ ι ℝ}
  {A' : SqR τ} {B' : Matrix τ κ ℝ} {F' : Matrix κ τ ℝ}

theorem Access.screen (g : Profile W C) (h : Access W L R Q H)
    {M M' : SqR σ} {r c : (ι ⊕ κ) ≃ σ} {r' c' : (τ ⊕ κ) ≃ σ}
    (hr : M.submatrix r c = fromBlocks A B F D)
    (hr' : M'.submatrix r' c' = fromBlocks A' B' F' D)
    (ha : A.det ≠ 0) (ha' : A'.det ≠ 0) (hm : M.det ≠ 0)
    (hp : Controls (load A B F - load A' B' F') (coat L W R a))
    (hq : Controls (outside M r c) Q) (he : 0 ≤ a) (ht : 2 * (a*H*C^2) ≤ 1) :
    M'.det ≠ 0 ∧
    |Real.log (M'.det^2/M.det^2) - Real.log (A'.det^2/A.det^2)| ≤
      4 * (a*(H*C) * Fintype.card Ω) ∧
    Controls (outside M' r' c' - outside M r c) ((2:ℝ) • (Q*(coat L W R a*Q))) ∧
    Controls (R*((outside M' r' c' - outside M r c).map abs)*L)
      ((2*a*H^2*C^2) • W) := by
  obtain ⟨hw,hv⟩ := h.contract g he ht
  obtain ⟨hn,hg,hs⟩ := screened _ _ _ _ _ _ _ M M' r c r' c' hr hr' ha ha' hm _ _ _ hp hq hw
  have hh := hs.chain (h.major.mul hv)
  rw [Matrix.mul_smul] at hh
  refine ⟨hn,?_,hh,?_⟩
  · rw [← div_pow,← div_pow,log_sq,log_sq,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hb := (le_abs_self _).trans hv.tr
    rw [trace_smul,smul_eq_mul] at hb
    linarith only [hb,hg,h.closed g he]
  have hk : Controls ((outside M' r' c' - outside M r c).map abs)
      ((2:ℝ) • (Q*(coat L W R a*Q))) := by
    intro i j
    rw [Matrix.map_apply,abs_abs]
    exact hh i j
  apply ((h.right.mul hk).mul h.left).chain
  rw [Matrix.mul_smul,Matrix.smul_mul,show 2*a*H^2*C^2 = 2*(a*H^2*C^2) by ring,mul_smul]
  exact (h.opened g he).inflate (by norm_num)

end AH.Wick.Patch
