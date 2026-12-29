module

public import Pairing.FixedChoices
public import Pairing.SightLaw
public import Pairing.FacePhysical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform cell tests from unnormalized sums of electronic records -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records Census.Group GibbsTrace Panel Veil QXY.Ray Filter Topology Function Spectral

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {N n m w L j r : ℕ} {δ : I → X} {t U μ β ρ p a h H : ℝ} {i : I}
    {d : C → C → ℕ} {S : Finset C}
local notation "W₀" => Z δ t U μ β
local notation "X₀" => samples δ t U μ β i N
local notation "v₀" => original δ t U μ β i
local notation "T₀" => Record X N

def ScaledMass (δ : I → X) (t U μ β : ℝ) (i : I) (N : ℕ) :=
  Z δ t U μ β / 2 ≤ (samples δ t U μ β i N).total ∧
    ∀ f, (samples δ t U μ β i N).sum f = fullSample δ t U μ β i f

theorem normal_law (δ : I → X) (t μ : ℝ) (i : I) (hU : 0 < U) (hβ : 0 < β) :
    ∀ᶠ N in atTop, ScaledMass δ t U μ β i N :=
  eventually_mass δ t μ i hU hβ

namespace ScaledMass
variable (h₀ : ScaledMass δ t U μ β i N)
include h₀

theorem positive : 0 < (X₀).total := (half_pos (Z_pos δ t U μ β)).trans_le h₀.1

theorem mass_event (P : T₀ → Prop) [DecidablePred P] :
    (X₀).total * (X₀).law h₀.positive (fun T => bit (P T)) =
      ∑ T ∈ univ.filter P, v₀ T := by
  rw [Cubic.Mass.full,h₀.2,fullSample,sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases hP : P T <;> simp [bit,hP,original]

theorem joint {k : ℕ} (P : T₀ → Prop) [DecidablePred P] (hk : 0 < k) (ha : 1 ≤ 2*a)
    (hp : 0 ≤ p) (he : ∑ T ∈ univ.filter P, v₀ T ≤ a*W₀*p^k) :
    (X₀).law h₀.positive (fun T => bit (P T)) ≤ (2*a*p)^k := by
  have hz := h₀.positive
  have ha' : 0 ≤ a := by linarith only [ha]
  rw [← mul_le_mul_iff_right₀ hz,mass_event h₀,mul_pow]
  have ht : a*W₀ ≤ (X₀).total * (2*a) := by
    linarith only [mul_le_mul_of_nonneg_left h₀.1 ha']
  rw [← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right
    (ht.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ ha hk.ne') hz.le)) (by positivity))

end ScaledMass

end AH.Sweep.Beacon
