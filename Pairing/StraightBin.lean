module

public import Pairing.PreparedLaw
public import Pairing.FinePins
public import Pairing.PinSpan
import Mathlib.Tactic.Abel

/-! # Embedding a bin that avoids the antiperiodic seam into the full sweep -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock

variable {n : ℕ} {X I J : Type} {b : Bin n} {l r u : ℕ}

def Bin.stage (b : Bin n) (k : ℕ) : Fin (side n) := (Wire.zIndex n).symm (b.slot k)

def Straight (b : Bin n) := ∀ i < b.len, (b.stage i).val = (b.stage 0).val+i

def linearBin (n i m : ℕ) (h : i+m ≤ side n) : Bin n := ⟨(i:Coord n)-1,m,by omega⟩

theorem linear_stage {i m : ℕ} (h : i+m ≤ side n) (hk : u < m) :
    ((linearBin n i m h).stage u).val = i+u := by
  have he : (linearBin n i m h).slot u = ((i+u:ℕ):Coord n) := by
    simp only [linearBin,Bin.slot,Bin.cut,Nat.cast_add,Nat.cast_one]
    abel
  rw [Bin.stage,he]
  exact ZMod.val_natCast_of_lt (by omega : i+u < side n)

theorem linear_straight {i m : ℕ} (h : i+m ≤ side n) : Straight (linearBin n i m h) := by
  intro k hk
  change k < m at hk
  rw [linear_stage h hk,linear_stage h (by omega : 0 < m),Nat.add_zero]

theorem Straight.lt (hb : Straight b) (hl : l < b.len) (hr : r < b.len) :
    b.stage l < b.stage r ↔ l < r := by
  rw [Fin.lt_def,hb _ hl,hb _ hr]
  omega

theorem Straight.middle (hb : Straight b) (hr : r < b.len) (hl : l < r)
    {v : Fin (side n)} (h₁ : b.stage l < v) (h₂ : v < b.stage r) :
    ∃ k, l < k ∧ k < r ∧ b.stage k = v := by
  have := hb _ (hl.trans hr)
  have := hb _ hr
  refine ⟨v.val - (b.stage 0).val,by omega,by omega,Fin.ext ?_⟩
  rw [hb _ (by omega)]
  omega

variable {T : Record X (side n)} {e : J ↪ X} {S : Finset (Coord n)} {j : J} {p : Bool}

theorem projected_mark (hs : b.indices ⊆ S) (hu : u < b.len) :
    b.marks (projected e S T) j u p ↔ T (b.stage u) = some (e j,p) := by
  rw [Bin.marks,and_iff_right hu,projected,readout,shown,ite_eq_left (hs (b.slot_mem hu)),
    observe_some]
  rfl

variable [AddCommGroup X] [Fintype X] (I : Type) [Fintype I]

def fineSpan (x : X) (hb : Straight b) (hl : l < r) (hr : r < b.len) :
    Span (Depth (side n) (Sweep.width X I)) X :=
  ⟨x,pinSlot X I (b.stage l),pinSlot X I (b.stage r),
    pins_strict X I ((hb.lt (hl.trans hr) hr).mpr hl)⟩

theorem recorded {q : Bool} (hb : Straight b) (hs : b.indices ⊆ S)
    (hi : Interval b (projected e S T) j l r)
    (hl : b.marks (projected e S T) j l p) (hr : b.marks (projected e S T) j r q) :
    (fineSpan I (e j) hb hi.lt hi.bound).BoundedBy (finePins I T) p q := by
  constructor
  · exact (fine_some I T).mpr ⟨_,rfl,(projected_mark hs hl.1).mp hl⟩
  · exact (fine_some I T).mpr ⟨_,rfl,(projected_mark hs hr.1).mp hr⟩
  intro t ht ht' v hv
  obtain ⟨i,rfl,he⟩ := (fine_some I T).mp hv
  obtain ⟨k,h₁,h₂,rfl⟩ := hb.middle hi.bound hi.lt ((pins_strict X I).lt_iff_lt.mp ht)
    ((pins_strict X I).lt_iff_lt.mp ht')
  have hh := hi.empty k ⟨v,(projected_mark hs (h₂.trans hi.bound)).mpr he⟩
  omega

end AH.Census.Group
