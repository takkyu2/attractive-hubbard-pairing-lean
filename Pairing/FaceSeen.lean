module

public import Pairing.FaceJoint
public import Pairing.RideStation
public import Pairing.RideCharge

/-! # Identifying a particle on a stationary time slice by an actual clock mark -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Filter Topology

variable {n m : ℕ} {X I J : Type} [Fintype X] [Fintype J] [Fintype I] [AddCommGroup X]
    (e : J ↪ X) (Q : Bits J → Prop) {δ : I → X} {l k ε t U μ β : ℝ}
    {a : Coord n} {S : Finset (Coord n)}

open AH.Census.Group
variable {b : Bin n} {z : State J n} {R : Tape n J} {x y : Bits J} {r u v : ℝ}

open Sweep Wick.Clock

omit [Fintype X] [AddCommGroup X] in
theorem span_test {N : ℕ} {s : Span N X} {p : Bool} {i : Fin (N+1)} {R : Pins N X}
    (hs : s.BoundedBy R p p) (hl : s.lo ≤ i) (hr : i < s.hi) :
    onSpan R i s.site ↔ p = true := by
  refine ⟨?_,fun he => ⟨s,by rw [he] at hs; exact hs,rfl,hl,hr⟩⟩
  rintro ⟨d,hd,he,hl',hr'⟩
  let v : Fin (N+1) := ⟨i.val+1,by omega⟩
  have hv : i < v := Nat.lt_succ_self _
  obtain ⟨j,hj⟩ := (s.pos_iff v).mpr ⟨hl.trans_lt hv,hr⟩
  obtain ⟨k,hk⟩ := (d.pos_iff v).mpr ⟨hl'.trans_lt hv,hr'⟩
  exact (hs.collision hd (i := j) (j := k) (by rw [Span.pos,Span.pos,hj,hk,he])).2.1

def present (I : Type) [Fintype I] (T : Record X (side n)) (a : Fin (side n)) (x : X) :=
  decide (onSpan (finePins I T) (pinSlot X I a) x)

def copied (b : Bin n) (T : Record X (side n)) (x : X) (p : Bool) :=
  ∃ i < b.len, T (b.stage i) = some (x,p)

variable {e} {B C : Type} [Fintype B] {c : C} {F : J → C} {D : B → Bin n}
    {T : Record X (side n)} {L K h : ℕ} {a₀ : Fin (side n)} {i : B}

omit [Fintype J] in
theorem recorded_mark (g : Scan e δ F c S D T K L h) (hb : Straight (D i))
    (h₀ : Station e F c S D T L i a₀) {j} (hj : F j = c) :
    copied (D i) T (e j) (present I T a₀ (e j)) := by
  obtain ⟨k,hk,he⟩ := mem_image.mp h₀.site
  have hv := mem_range.mp hk
  have hm := (D i).middle L hv (by rw [he]; exact h₀.center)
  obtain ⟨l,r,hi,hl,hr⟩ := enclosing (g.read.pins i) hj (i := k) (by omega) (by omega)
  obtain ⟨u,hu⟩ := h₀.still
  obtain ⟨p,hp⟩ := hi.left
  obtain ⟨q,hq⟩ := hi.right
  have hpq := (hu j hj _ _ hq).trans (hu j hj _ _ hp).symm
  subst q
  have ha : (D i).stage k = a₀ := by simp [Bin.stage,he]
  have h₁ := (pins_strict X I).monotone ((show (D i).stage l ≤ (D i).stage k from by rw [Fin.le_def,hb l (hl.trans_lt hv),hb k hv]; omega))
  have h₂ := pins_strict X I ((hb.lt hv hi.bound).mpr hr)
  rw [ha] at h₁ h₂
  have h₃ := span_test (recorded I hb (g.layout.sub i) hi hp hq) h₁ h₂
  have hh : present I T a₀ (e j) = p :=
    Bool.eq_iff_iff.mpr (by rw [present,decide_eq_true_eq]; exact h₃)
  exact ⟨l,hp.1,hh.symm ▸ (projected_mark (g.layout.sub i) hp.1).mp hp⟩

end AH.Census.Face
