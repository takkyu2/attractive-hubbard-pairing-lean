module

public import Pairing.FibreOut
public import Pairing.ListNorm

/-! # The joint sampling space keeps all the data of the original trajectories -/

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

local instance outcomes (M : Mix u v p η J) : Fintype M.plan.Out :=
  Plan.outputs M.plan

def mass := M.realSum (fun _ _ _ => 1)

theorem choose (h : 0 < M.mass) :
    ∃ μ : Mean M.plan.Out, M.plan.Samples μ id M.mass :=
  Plan.sample (M.closed (fun _ _ _ => 1)) h

def read (F : M.Field) (x : M.plan.Out) := M.value F (M.plan.before x)

theorem restore {μ : Mean Ω} {x : Ω → M.plan.Out} (h : M.plan.Samples μ x Z)
    (F : M.Field) : Z * μ (fun o => M.read F (x o)) = M.realSum F :=
  (h.ground _).trans (M.closed F)

end Mix
end AH.Fibre
