module

public import Pairing.CubeFloor
import Mathlib.Tactic.Linarith

/-! # The finite list of ordered cubic edges needed at the coarse scale -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function


variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

abbrev Link (n : ℕ) := {p : Cell n × Cell n // gap p.1 p.2 ≤ 3}

namespace Link

def src (e : Link n) : Cell n := e.val.1
def dst (e : Link n) : Cell n := e.val.2

theorem close (e : Link n) : gap e.src e.dst ≤ 3 := e.property

theorem unique {e f : Link n} (hs : e.src = f.src) (hd : e.dst = f.dst) :
    e = f := Subtype.ext (Prod.ext hs hd)

theorem bound (n : ℕ) : degree (src (n := n)) (7^4) := by
  intro S
  have hh (x : Cell n) (_ : x ∈ S.image src) :
      ∑ _e ∈ S.filter (fun e => src e = x), (1:ℕ) ≤ 7^4 := by
    rw [sum_const,smul_eq_mul,mul_one]
    refine le_trans ?_ (ball_card x 3)
    refine card_le_card_of_injOn dst (fun e he => inside.mpr ?_) ?_
    · rw [← (mem_filter.mp he).2]; exact e.close
    intro e he f hf h
    exact unique ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h
  have hc := sum_le_sum hh
  rw [sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem src he),sum_const,sum_const,
    smul_eq_mul,mul_one,smul_eq_mul,mul_comm] at hc
  exact hc

end Link
end AH.Cubic
