module

public import Pairing.FaceError
public import Pairing.Measurement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A one-colour split with two nonnegative doubled accounts -/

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
local notation "ℱ" => (fun q => Letter.val (Sweep.letters δ t U μ β i (dt (side n)) q))
local notation "𝒞" => Sweep.combined δ t U μ β i (dt (side n))
local notation "𝓜" => Sweep.spacetime δ t U μ β i
local notation "𝒯" => (toLast (Equiv.symm (zIndex n) a))

def portion : ℝ := clip a P (ℱ ∘ T ∘ (zIndex n).symm)
local notation "𝒜" => portion a δ t U μ β i

theorem portion_word :
    𝒜 P T = ((Sweep.word δ t U μ β i (T ∘ 𝒯)).val * proj P).trace := by
  rw [portion,clip_word,Sweep.word,chain_val]; rfl

theorem portion_sum :
    𝒜 P T + 𝒜 (fun x => ¬P x) T = (𝓜 T).det := by
  rw [portion,portion,whole,Sweep.grid_value,Sweep.weight_eq,Sweep.word,chain_val]
  simp only [cycleProd,Function.comp_def,Equiv.symm_apply_apply]

theorem doubled :
    clip a (duplex P) (𝒞 ∘ T ∘ (zIndex n).symm) = Records.mass U β T * (𝒜 P T)^2 := by
  let p := fun k => rates (β*U/2) (β*U/2*Fintype.card X) (dt (side n)) (T ((zIndex n).symm k))
  have he := clip_kron a P (ℱ ∘ T ∘ (zIndex n).symm) p
  rw [← Equiv.prod_comp (zIndex n) p] at he
  simpa only [p,portion,Function.comp_def,Equiv.symm_apply_apply,Records.mass,Records.weight,
    Sweep.combined] using! he

theorem separation (h : 0 ≤ Records.mass U β T) :
    Records.mass U β T * (𝓜 T).det^2 ≤
      2*(Records.mass U β T*(𝒜 P T)^2 + Records.mass U β T*(𝒜 (fun x => ¬P x) T)^2) := by
  rw [← portion_sum a δ t U μ β i P,← mul_add,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (𝒜 P T-𝒜 (fun x => ¬P x) T)]) h

theorem portion_total :
    (∑ T : Record X (side n), Records.mass U β T*(𝒜 P T)^2) =
      ∑ T : Record X (side n), Records.mass U β T *
        ((Sweep.word δ t U μ β i T).val * proj P).trace^2 := by
  refine Fintype.sum_equiv ((𝒯).symm.arrowCongr (Equiv.refl (Mark X))) _ _ fun R => ?_
  change _ = Records.mass U β (R ∘ 𝒯) * ((Sweep.word δ t U μ β i (R ∘ 𝒯)).val * proj P).trace^2
  rw [portion_word,Sweep.same_mass]

end AH.Census.Face
