module

public import Pairing.MosaicClear
public import Pairing.FaceEdge
import Mathlib.Tactic.Ring

/-! # Three consecutive bins per period with a static bin on either side -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel


structure Trio (n p : ℕ) where
  offset : ℕ
  edge : ℕ
  core : ℕ
  pos : 0 < edge
  size : edge ≤ core
  stop : offset + p*(4*edge+2*core) ≤ side n

namespace Trio

abbrev Slot (p : ℕ) := Fin p × Option Bool

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

def period := 4*F.edge + 2*F.core
def beginAt (i : Fin p) := F.offset + i.val*F.period

def extent : Option Bool → ℕ
  | none => 2*F.core
  | some _ => 2*F.edge

def shift : Option Bool → ℕ
  | some false => 0
  | none => 2*F.edge
  | some true => 2*F.edge+2*F.core

def base (x : Slot p) := F.beginAt x.1 + F.shift x.2

theorem contained (x : Slot p) :
    F.beginAt x.1 ≤ F.base x ∧ F.base x + F.extent x.2 ≤ F.beginAt x.1 + F.period := by
  refine ⟨Nat.le_add_right ..,?_⟩
  unfold base period
  rw [add_assoc]
  apply Nat.add_le_add_left
  rcases x.2 with _|⟨_|_⟩ <;> simp [shift,extent] <;> omega

theorem earlier (he : i < j) : F.beginAt i + F.period ≤ F.beginAt j := by
  unfold beginAt
  rw [add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _

theorem limit (i : Fin p) : F.beginAt i + F.period ≤ F.offset + p*F.period := by
  unfold beginAt
  rw [add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _

def full := linearBin n F.offset (p*F.period) F.stop

def bins (x : Slot p) :=
  linearBin n (F.base x) (F.extent x.2)
    ((F.contained x).2.trans ((F.limit x.1).trans F.stop))

theorem length_bound (x : Slot p) : 2*F.edge ≤ (F.bins x).len ∧
    (F.bins x).len ≤ 2*F.core := by
  have := F.size
  change 2*F.edge ≤ F.extent x.2 ∧ F.extent x.2 ≤ 2*F.core
  cases x.2 <;> simp only [extent] <;> omega

theorem first (x : Slot p) : (F.bins x).first = F.base x := by
  have hh : 0 < F.extent x.2 := lt_of_lt_of_le (by have := F.pos; omega) (F.length_bound x).1
  exact (linear_stage _ hh).trans (Nat.add_zero _)

theorem last (x : Slot p) : (F.bins x).stop = F.base x + F.extent x.2 := by
  rw [Bin.stop,F.first]; rfl

theorem linear_mem {i m : ℕ} (h : i+m ≤ side n) (v : Fin (side n)) :
    Wire.zIndex n v ∈ (linearBin n i m h).indices ↔ i ≤ v.val ∧ v.val < i+m := by
  constructor
  · intro hv
    obtain ⟨j,hj,he⟩ := mem_image.mp hv
    have hm : j < m := mem_range.mp hj
    have hh : (linearBin n i m h).stage j = v := by rw [Bin.stage,he,Equiv.symm_apply_apply]
    have ht := linear_stage h hm
    rw [hh] at ht
    omega
  intro hv
  have hj : v.val-i < m := by omega
  have ht : (linearBin n i m h).stage (v.val-i) = v := by
    apply Fin.ext
    rw [linear_stage h hj]
    omega
  refine mem_image.mpr ⟨v.val-i,mem_range.mpr hj,?_⟩
  exact (Wire.zIndex n).symm_apply_eq.mp ht

theorem mem_full (v : Fin (side n)) :
    Wire.zIndex n v ∈ F.full.indices ↔ F.offset ≤ v.val ∧ v.val < F.offset+p*F.period :=
  linear_mem F.stop v

theorem mem (x : Slot p) (v : Fin (side n)) :
    Wire.zIndex n v ∈ (F.bins x).indices ↔ F.base x ≤ v.val ∧ v.val < F.base x+F.extent x.2 :=
  linear_mem _ v

end Trio

end AH.Census.Group
