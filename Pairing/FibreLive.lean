module

public import Pairing.FibreRisk

/-! # A sampled outcome gives a supported interaction and trajectory at each name -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

namespace Mix
variable [Fintype J] (M : Mix u v p η J)

open Quotas

def live (j : J) (r : (M.part j).Perm) (f : (M.part j).I → (M.part j).X) :=
  M.weight j ≠ 0 ∧ raw (M.part j).K (shut _) r ≠ 0 ∧
    Roll.law (fun i => (M.part j).P i (line r (shut _) i)) f ≠ 0 ∧
    (M.part j).g.factor (line r (shut _)) f ≠ 0

omit [Fintype C] in
theorem only_live : M.realSum (fun j r f => bit (¬ M.live j r f)) = 0 := by
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : M.weight j = 0
  · rw [hj,zero_mul]
  rw [mul_eq_zero]
  right
  refine sum_eq_zero fun r _ => ?_
  rw [Deck.actual]
  by_cases hr : raw (M.part j).K (shut _) r = 0
  · rw [hr,zero_mul]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun f _ => ?_)
  dsimp only
  by_cases hf : Roll.law (fun i => (M.part j).P i (line r (shut _) i)) f = 0
  · rw [hf,zero_mul]
  by_cases hg : (M.part j).g.factor (line r (shut _)) f = 0
  · rw [Graph.tiltFactor,hg,zero_mul,zero_mul,mul_zero]
  rw [bit_false (not_not.mpr (show M.live j r f from ⟨hj,hr,hf,hg⟩)),mul_zero,mul_zero]

def used (x : M.plan.Out) := Roll.take (line x.2.1 (shut _)) x.1.2.1
def supported (x : M.plan.Out) := M.live x.1.1 x.2.1 (M.used x)

theorem support {μ : Mean Ω} {x : Ω → M.plan.Out} (h : M.plan.Samples μ x Z)
    (hz : 0 < Z) {o : Ω} (ho : prob μ o ≠ 0) : M.supported (x o) := by
  have he : Z * μ (fun w => bit (¬M.supported (x w))) = 0 :=
    (M.restore h (fun j r f => bit (¬M.live j r f))).trans M.only_live
  by_contra hn
  have hh : prob μ o ≤ μ (fun w => bit (¬M.supported (x w))) :=
    μ.mono fun w => bit_mono fun hw => hw.symm ▸ hn
  exact ho (le_antisymm (hh.trans ((mul_eq_zero.mp he).resolve_left hz.ne').le)
    (prob_nn _ _))

end Mix
end AH.Fibre
