module

public import Pairing.ListLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sampling a complete labeling on its own finite space -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

namespace Plan

variable {L : Plan u v p η J} {x : Ω → L.Out}

local instance outputs (P : Plan u v p η J) : Fintype P.Out := by
  unfold Out ListAt
  infer_instance

theorem full_mono {f g : L.Out → ℝ} (h : ∀ o, f o ≤ g o) : L.full f ≤ L.full g :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (h _) (mass_nn _ _ _ _ _ (L.terms j).pos ..)) (L.nn j)

theorem full_scale (a : ℝ) (f : L.Out → ℝ) :
    L.full (fun o => f o * a) = L.full f * a := by
  simp only [full,sum_mul,mul_assoc]

theorem sample (hn : L.closed (fun _ => 1) = Z) (hz : 0 < Z) :
    ∃ μ : Mean L.Out, L.Samples μ id Z := by
  let μ : Mean L.Out := {
    apply := fun f => L.full f / Z
    const := fun a => by
      have he := L.original (fun _ => 1)
      have hg := L.full_scale a (fun _ => 1)
      rw [he,hn] at hg
      simp only [one_mul] at hg
      rw [hg,mul_div_cancel_left₀ _ hz.ne']
    add := fun f g => by simp only [full,mul_add,sum_add_distrib,add_div]
    scale := fun a f => by
      simp only [mul_comm a,full_scale,div_mul_eq_mul_div]
    mono := fun h => div_le_div_of_nonneg_right (full_mono h) hz.le
  }
  exact ⟨μ,fun f => mul_div_cancel₀ _ hz.ne'⟩

end Plan
end AH.Label
