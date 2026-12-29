module

public import Pairing.RayAdvance
public import Pairing.RayPlane
import Mathlib.Tactic.Linarith

/-! # A nearest-neighbor current in the tube of the random centers -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function

variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

variable {A B : Cell n} {v : Bool → ℤ} {F : Cell n → Cell n}

def rail (v : Bool → ℤ) (o : Sample w) (p : Site n) :=
  ∃ j ≤ w, ∃ k : ℤ, (k - line v o false j).natAbs ≤ 3 ∧ p = (↑j,↑k)

theorem at_pos (v : Bool → ℤ) (o : Sample w) (ht : t ≤ w) : rail v o (pos v o t : Site n) :=
  ⟨t,ht,line v o false t,by simp,rfl⟩

namespace Frame
variable (h : Frame A B w v F) (o : Sample w)
include h

theorem walk (ht : t ≤ w) :
    Walk (rail v o) (pos v o 0 : Site n) (pos v o t) := by
  induction t with
  | zero => exact rest ..
  | succ t ih =>
    have ht' := Nat.le_of_succ_le ht
    have hh : Walk (rail v o) (pos v o t : Site n) (↑(t+1 : ℕ),↑(line v o false t)) := by
      simpa [pos,step] using advance (at_pos v o (n := n) ht') false
    refine ((ih ht').join hh).join ?_
    have hl : (line v o false t - line v o false (t+1)).natAbs ≤ 3 :=
      line_change (h.tilt false) o (r := 1) (by omega) le_rfl
    exact climb (i := line v o false t) (j := line v o false (t+1))
      (fun k hk => ⟨t+1,ht,k,hk.trans hl,rfl⟩)

theorem rail_near {p : Site n} (hp : rail v o p) :
    ∃ j ≤ w, gap (plane F v o p) (center F v o j) ≤ 3 := by
  obtain ⟨j,hj,k,hk,rfl⟩ := hp
  refine ⟨j,hj,?_⟩
  rw [plane,center,h.rigid,gap,pair_max]
  simp only [pos,time_eq h.size hj,vertical_self.mpr rfl,_root_.max_zero,zero_max]
  exact cast_bound.trans hk

end Frame
end AH.Cubic.RayPath
