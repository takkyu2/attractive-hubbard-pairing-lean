module

public import Pairing.RidePulse
public import Pairing.PulseSelect

/-! # Reading both switches of a timed jump from the bits of its final record -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {T T' : Record X (side n)} {b : Bin n} {S : Finset (Coord n)}
    {K L h i l r : ℕ} {p : Bool} {e : J ↪ X} {j k : J} {x y : X}
    {P : Block X I n}

/-- A switch in global site coordinates, independent of the choice of scanner. -/
def FlipAt (T : Record X (side n)) (b : Bin n) (x : X) (p : Bool) (l r : ℕ) :=
  Switch b (projected (Function.Embedding.refl X) univ T) x p l r

omit [Fintype X] [AddCommGroup X] in
theorem FlipAt.read (hs : b.indices ⊆ S) (hx : e j = x) (hf : FlipAt T b x p l r) :
    Switch b (projected e S T) j p l r :=
  Switch.migrate (subset_univ _) hs hx.symm hf

omit [Fintype X] [AddCommGroup X] in
theorem FlipAt.last (hf : FlipAt T b x p l r) :
    r < b.len ∧ T (b.stage r) = some (x,!p) :=
  ⟨hf.right.1,(projected_mark (subset_univ _) hf.right.1).mp hf.right⟩

theorem Interval.read_flip (hs : b.indices ⊆ S) (ha : Interval b (projected e S T) j l r)
    (hb : Straight b)
    (hp : (fineSpan I (e j) hb ha.lt ha.bound).BoundedBy (finePins I T) p (!p)) :
    FlipAt T b (e j) p l r := by
  have hl : atPin (finePins I T) (pinSlot X I (b.stage l)) (e j) p := hp.first
  have hr : atPin (finePins I T) (pinSlot X I (b.stage r)) (e j) (!p) := hp.last
  rw [atPin,fine_slot] at hl hr
  refine Switch.migrate hs (subset_univ _) (e := e) (j := j) rfl ?_
  exact ⟨(projected_mark hs (ha.lt.trans ha.bound)).mpr hl,
    (projected_mark hs ha.bound).mpr hr,ha.lt,fun i q h => ha.empty i ⟨q,h⟩⟩

def TimedStep (T : Record X (side n)) (b : Bin n) (x y : X) (i : ℕ) :=
  ∃ l r l' r', FlipAt T b x true l r ∧ FlipAt T b y false l' r' ∧ max l l' = i

theorem Pulse.Jump.read_step (hj : Pulse.Jump e S T b j k h i P) (hs : b.indices ⊆ S)
    (hp : P.valid (finePins I T)) : TimedStep T b P.lower.site P.upper.site i := by
  obtain ⟨a,b',c,d,hb,hw,he,_,rfl⟩ := hj
  exact ⟨c,d,a,b',hw.d.read_flip hs hb hp.2.1,hw.a.read_flip hs hb hp.1,
    (max_comm _ _).trans he⟩

end AH.Census.Group
