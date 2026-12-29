module

public import Pairing.FibreTable

/-! # The marginal of all actual trajectories, for either sector and any observable -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

namespace Deck
variable (M : Deck u v p η)

def actual (r : M.Perm) (w : M.I → Option Bool) (F : (M.I → M.X) → ℝ) :=
  raw M.K w r * mean (fun i => M.P i (line r w i))
    (fun f => M.g.tiltFactor M.V (line r w) f * F f)

theorem tracks_eq (r : M.Perm) {w : M.I → Option Bool} (hw : singly w)
    (F : (M.I → M.X) → ℝ) :
    M.event r w (fun t _ => F (Roll.take (line r w) t)) = M.actual r w F := by
  rw [event,actual]
  by_cases hp : raw M.K w r = 0
  · simp only [hp,zero_mul]
  rw [← look (line r w) M.dice,mean]
  refine congrArg (_ * ·) (sum_congr rfl fun t _ => ?_)
  simp only [← sum_mul,reading,price,
    M.g.pieces (line r w) t M.o M.dist M.a M.V M.ord M.near (M.bound r w hw hp)]

theorem recover (r : M.Perm) {w : M.I → Option Bool} (hw : singly w)
    (F : (M.I → M.X) → ℝ) :
    ∑ x : M.Index, M.rate x * (raw (M.kernel x) w r * F (Roll.take (line r w) x.1)) =
      M.actual r w F :=
  (M.unravel r hw (fun x => F (Roll.take (line r w) x.1))).trans (M.tracks_eq r hw F)

end Deck
end AH.Fibre
