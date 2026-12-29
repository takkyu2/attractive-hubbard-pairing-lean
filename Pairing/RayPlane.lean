module

public import Pairing.RayCenter
import Mathlib.Tactic.Linarith

/-! # Extending the third coordinate to a periodic graph over a whole plane -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function

variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

variable {A B : Cell n} {v : Bool → ℤ} {F : Cell n → Cell n}

def time (w : ℕ) (x : Coord n) := min w (vertical 0 x)
def plane (F : Cell n → Cell n) (v : Bool → ℤ) (o : Sample w) (p : Site n) :=
  F (p,line v o true (time w p.1))

theorem time_le (w : ℕ) (p q : Site n) :
    time w p.1 ≤ time w q.1 + dist p q := by
  have ht := reach q.1 p.1
  rw [show vertical q.1 p.1 = vertical p.1 q.1 from dist_symm ..] at ht
  unfold time
  rw [pair_max]
  omega

theorem time_eq (hw : 2*w ≤ QXY.side n) (ht : t ≤ w) : time w (t:Coord n) = t := by
  rw [time,straight (by omega),min_eq_right ht]

theorem cast_bound {i j : ℤ} : vertical (i:Coord n) j ≤ (i-j).natAbs :=
  vertical_le.mpr ⟨j-i,by omega,by rw [Int.cast_sub,add_sub_cancel]⟩

namespace Frame
variable (h : Frame A B w v F) (o : Sample w)

include h

theorem upper (p q : Site n) : gap (plane F v o p) (plane F v o q) ≤ 3*dist p q := by
  rw [plane,plane,h.rigid,gap]
  refine max_le (by dsimp; omega) (cast_bound.trans ?_)
  exact line_change (h.tilt true) o (time_le _ p q) (by rw [dist_symm p]; exact time_le _ q p)

theorem lower (p q : Site n) : dist p q ≤ gap (plane F v o p) (plane F v o q) := by
  rw [plane,plane,h.rigid,gap]
  exact le_max_left ..

theorem center_at (ht : t ≤ w) :
    plane F v o (pos v o t) = center F v o t := by
  unfold plane center
  simp only [pos,time_eq h.size ht]

theorem start_at : plane F v o (pos v o 0) = A := by
  rw [h.center_at o (Nat.zero_le _),center]
  simp only [pos,line_first,Int.cast_zero,Nat.cast_zero]
  exact h.beginAt

theorem stop_at : plane F v o (pos v o w) = B := by
  rw [h.center_at o le_rfl,center,pos,line_last (h.tilt true),line_last (h.tilt false)]
  simpa only [point,Int.cast_natCast] using h.endAt

end Frame
end AH.Cubic.RayPath
