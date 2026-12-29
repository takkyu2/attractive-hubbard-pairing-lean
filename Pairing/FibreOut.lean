module

public import Pairing.FibreMix

/-! # Recovering all three interacting partition sums from one label plan -/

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

theorem exterior (F : M.plan.In → ℝ) :
    M.plan.closed F = ∑ j, M.weight j * ∑ r : (M.part j).Perm,
      (M.part j).event r (shut _) (fun t z =>
        F ⟨⟨j,(M.part j).idx (line r (shut _)) t z⟩,r⟩) := by
  rw [Plan.closed,Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  change (∑ x : (M.part j).Index, (M.weight j * (M.part j).rate x) *
    ∑ r : (M.part j).Perm, raw ((M.part j).kernel x) (shut _) r * F ⟨⟨j,x⟩,r⟩) = _
  simp only [mul_assoc,← mul_sum]
  refine congrArg (_ * ·) ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ =>
    (M.part j).unravel r (.inl rfl) (fun x => F ⟨⟨j,x⟩,r⟩)

theorem closed (F : M.Field) : M.plan.closed (M.value F) = M.realSum F := by
  rw [exterior,realSum]
  exact sum_congr rfl fun j _ => congrArg (_ * ·) (sum_congr rfl fun r _ =>
    (M.part j).tracks_eq r (.inl rfl) (F j r))

theorem opened (z : Bool) : M.plan.openSum z = M.cutSum z := by
  rw [Plan.openSum,Fintype.sum_sigma,cutSum]
  refine sum_congr rfl fun j _ => ?_
  change (∑ x : (M.part j).Index, (M.weight j * (M.part j).rate x) *
    broken ((M.part j).kernel x) z) = _
  simp only [broken,Label.total,mul_assoc,← mul_sum]
  refine congrArg (_ * ·) ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simpa only [mul_one] using
    (M.part j).recover r (.inr ⟨i,z,rfl⟩) (fun _ => 1)

end Mix
end AH.Fibre
