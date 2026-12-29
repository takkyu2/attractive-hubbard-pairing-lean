module

public import Pairing.TrioBand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Central cuts in the reserved bins and their row cost -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "𝓓₇" => F.bins
local notation "𝓢₇" => F.full.indices

variable {τ E D r : ℝ} {C J X I : Type} [AddCommGroup X] [Fintype X] [Fintype I]
    {c : C} {e : J ↪ X} {f : J → C} {T : Record X (side n)} {k : ℕ}
local notation "𝓣₇" => (projected e 𝓢₇ T)
local notation "𝓟₇" => F.reserved

def cut (i : Fin p) (t : Bool) := (F.bins (i,some t)).stage F.edge

def rows (k : ℕ) := univ.biUnion fun z : Fin p × Bool => faceRows k (F.cut z.1 z.2)

theorem faces (k : ℕ) (i : Fin p) (t : Bool) : faceRows k (F.cut i t) ⊆ F.rows k :=
  fun _ h => mem_biUnion.mpr ⟨(i,t),mem_univ _,h⟩

theorem has_cut (k : ℕ) (i : Fin p) (t : Bool) : F.cut i t ∈ F.rows k :=
  F.faces k i t (mem_filter.mpr ⟨mem_univ _,le_rfl,Nat.le_add_right ..⟩)

theorem cost (k : ℕ) : (F.rows k).card ≤ p*2*(2*k+1) := by
  refine card_biUnion_le.trans ((sum_le_sum fun z _ => faceRows_size k (F.cut z.1 z.2)).trans ?_)
  simp

theorem moment (i : Fin p) (t : Bool) :
    (F.cut i t).val = F.base (i,some t)+F.edge := by
  have := F.pos
  exact linear_stage _ (by change F.edge < 2*F.edge; omega)

theorem centered (h : 3*L < F.edge) (i : Fin p) (t : Bool) :
    central (F.bins (i,some t)) L (F.cut i t) :=
  ⟨F.edge,by omega,by change F.edge+3*L < 2*F.edge; omega,rfl⟩

theorem matched (i : Fin p) :
    (F.bins (i,some false)).stop = (F.bins (i,none)).first ∧
    (F.bins (i,none)).stop = (F.bins (i,some true)).first := by
  simp only [F.last,F.first,base,shift,extent,add_zero,add_assoc,and_self]

omit [AddCommGroup X] [Fintype X] in
theorem move (hs : ¬motionAt f c 𝓢₇ 𝓟₇ 𝓣₇)
    (hx : x ∈ moving f c 𝓓₇ 𝓣₇) : x.2 = none := by
  obtain ⟨i,_|b⟩ := x
  · rfl
  exact False.elim (hs ⟨_,F.slot_in (i,some b),F.reserved_in i b,(mem_filter.mp hx).2⟩)

end AH.Census.Group.Trio
