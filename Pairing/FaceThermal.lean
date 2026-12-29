module

public import Pairing.FaceLedger
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the squared one-colour projection gives the physical Gibbs measurement -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Wire

open Filter Topology
open scoped Kronecker Matrix.Norms.Operator

variable {ι α σ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  {n m : ℕ} (a : Coord n)
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    (δ : I → X) (t U μ β : ℝ) (i : I) (P : Bits X → Prop)
    (T : Record X (side n))

theorem paired_trace : (heat δ t U μ β * (proj P ⊗ₖ proj P)).trace =
    Z δ t U μ β * Swarm.prob (H δ t U μ) β (duplex P) := by
  have hz := (Z_pos δ t U μ β).ne'
  have h : proj P ⊗ₖ proj P = proj (duplex P) := by
    ext ⟨x,y⟩ ⟨u,v⟩
    simp only [proj,kronecker_apply,diagonal_apply,Prod.mk.injEq,duplex]
    by_cases he : x = u <;> by_cases hf : y = v <;> simp [he,hf]
    split_ifs <;> grind
  rw [h,Swarm.prob,Finset.mul_sum]
  simp only [proj,trace,diag_apply,mul_diagonal]
  apply sum_congr rfl
  intro z _
  split
  · change heat δ t U μ β z z * 1 =
      Z δ t U μ β * ((Z δ t U μ β)⁻¹ • heat δ t U μ β) z z
    rw [Matrix.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hz,mul_one]
  simp

theorem upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n : ℕ) (a : Coord n), N = side n →
      (∑ T : Record X (side n), Records.mass U β T*(portion a δ t U μ β i P T)^2) ≤
        Z δ t U μ β * Swarm.prob (H δ t U μ) β (duplex P) + ε := by
  have ht := (Sweep.limit δ t U μ β i (proj P)).1
  rw [paired_trace] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))]
    with N h n a he
  rw [portion_total]
  subst N
  exact h

end AH.Census.Face
