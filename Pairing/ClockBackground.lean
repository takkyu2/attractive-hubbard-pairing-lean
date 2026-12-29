module

public import Pairing.WeightedWord
public import Pairing.IdleBoard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Time reflection for the exact, possibly asymmetric sweep -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep.Beacon
open GibbsTrace Wire Records
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {F : ℝ → SqR ι} {A : SqR ι}

omit [Nonempty ι] in
theorem doubled_speed (hf : HasDerivAt F A 0) (hi : F 0 = 1) (ha : A.IsSymm) :
    HasDerivAt (fun u : ℝ => F (u/2) * (F (u/2))ᵀ) A 0 := by
  let d := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hh : HasDerivAt (fun u : ℝ => (F u)ᵀ) Aᵀ 0 :=
    d.hasFDerivAt.comp_hasDerivAt _ hf
  have he := hf.fun_mul hh
  rw [hi,ha.eq,transpose_one,mul_one,one_mul] at he
  have ht : HasDerivAt (fun u => F u * (F u)ᵀ) (A+A) ((fun u : ℝ => u/2) 0) :=
    by simpa using! he
  have hv := ht.scomp 0 ((hasDerivAt_id' (0:ℝ)).div_const 2)
  rw [show (1/2:ℝ) • (A+A) = A by module] at hv
  exact hv

theorem background (hf : HasDerivAt F A 0) (hi : F 0 = 1) (ha : A.IsSymm)
    {Z : ℝ} (hz : (exp A).trace < Z) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, N = m+m → Priced m Z 1 (F (dt N)) := by
  have ht := product_limit (doubled_speed hf hi ha) (by simp [hi])
  have he := (continuous_id.matrix_trace.tendsto _).comp ht
  obtain ⟨M,hM⟩ := eventually_atTop.mp (he.eventually (ge_mem_nhds hz))
  filter_upwards [eventually_ge_atTop (M+M),eventually_gt_atTop (0:ℕ)] with N h h' m hm
  have hn : dt N = dt m / 2 := by
    have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [dt,hm,Nat.cast_add,← two_mul,dt]
    field_simp
  rw [hn]
  exact ⟨_,(one_smul ℝ _).symm,hM m (by omega)⟩

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  (δ : I → X) (t U μ β : ℝ) (i : I)

def back (u : ℝ) := ∑ q, combined δ t U μ β i u q

theorem back_speed :
    HasDerivAt (back δ t U μ β i) ((-β) • H δ t U μ) 0 ∧ back δ t U μ β i 0 = 1 := by
  let F := combined δ t U μ β i
  let M := oneColor δ t (μ+U/2) β
  let c : ℝ := β*U/2 * Fintype.card X
  let K := M ⊗ₖ 1 + 1 ⊗ₖ M + (-c) • (1 : Op X)
  let V := ∑ p : X × Bool, pin p ⊗ₖ pin p
  have hi := hasDerivAt_id' (0:ℝ)
  have h := consistent δ t (μ+U/2) β i
  have h₁ : HasDerivAt (fun u => F u none) K 0 := by
    have he := (((hi.mul_const c).const_sub 1).fun_smul (kron_deriv h.base h.base))
    rw [h.init] at he
    simpa only [K,M,c,emptyL,zero_mul,sub_zero,one_smul,one_mul,one_kronecker_one,
      add_comm ((1 : Single X) ⊗ₖ oneColor δ t (μ+U/2) β)] using! he
  have hh : back δ t U μ β i = fun u => F u none + (u*(β*U/2)) • V := by
    funext u
    rw [back,Fintype.sum_option]
    simp only [V,Finset.smul_sum]
    rfl
  rw [hh,← pin_generator]
  constructor
  · have hd := h₁.fun_add ((hi.mul_const (β*U/2)).smul_const V)
    rw [one_mul] at hd
    rw [show generator (oneColor δ t (μ + U / 2) β) (β * U / 2) pin -
      (β * U / 2 * Fintype.card X) • (1 : Op X) = K + (β*U/2) • V by
        unfold K M c V generator; module]
    exact hd
  simp [F,combined,letters,switched,rates,h.init,emptyL]

theorem back_price :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, N = m+m →
      Priced m (2*Z δ t U μ β) 1 (back δ t U μ β i (dt N)) := by
  obtain ⟨hf,hi⟩ := back_speed δ t U μ β i
  refine background hf hi ?_ ?_
  · show ((-β) • H δ t U μ)ᵀ = _
    rw [transpose_smul,(H_symm ..).eq]
  change Z δ t U μ β < _
  linarith only [Z_pos δ t U μ β]

end AH.Sweep.Beacon
