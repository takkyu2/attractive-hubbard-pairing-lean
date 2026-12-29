module

public import Pairing.TrioViews
public import Pairing.StampRead
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three observation faces with full adjacent periods -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}
local notation "N₇" => side n

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "ℓ₀" => (runLength A)

variable {c d r s : ℕ}

variable {w : ℕ}
local notation "𝔻₃" => (flank A a)

structure Reading (F : Trio n p) (i j : Fin p) (k r : ℕ) where
  row : Fin N₇
  pre : Fin p
  post : Fin p
  position : row.val = F.offset+r*k
  lower : F.cut i false < row
  upper : row < F.cut j true
  left : (F.bins (pre,some true)).stop = row.val
  right : (F.bins (post,some false)).first = row.val

variable {F} (z : F.Aligned A K q W m k) (hf : Focus i j q)
include z hf

theorem Aligned.reading (hl : 3 ≤ r) (hr : r+3 ≤ ℓ₀) : Nonempty (Reading F i j k r) := by
  have he : ℓ₀ = r + ((0+0)+(ℓ₀-r)) := by omega
  obtain ⟨u,hu⟩ := z.face he hl (by omega)
  obtain ⟨ha,hb⟩ := z.internal he hl (by omega) hf
  rw [Nat.add_zero] at hu ha hb
  obtain ⟨i',j',hl',hr'⟩ := z.seam hu (by omega) (by omega)
  exact ⟨⟨u,i',j',hu,by rw [Fin.lt_def,hu]; exact ha,by rw [Fin.lt_def,hu]; exact hb,hl',hr'⟩⟩

structure Views (F : Trio n p) (i j : Fin p) (k A a : ℕ) where
  room : a ≤ 2*A
  start : Reading F i j k (flank A a)
  middle : Reading F i j k (flank A a+a)
  finish : Reading F i j k (flank A a+(a+a))

theorem Aligned.triple (ha : a ≤ 2*A) (hc : 3 ≤ 𝔻₃) :
    Nonempty (Views F i j k A a) := by
  have he := flank_eq ha
  obtain ⟨x⟩ := z.reading hf hc (by omega)
  obtain ⟨y⟩ := z.reading hf (r := 𝔻₃+a) (by omega) (by omega)
  obtain ⟨z'⟩ := z.reading hf (r := 𝔻₃+(a+a)) (by omega) (by omega)
  exact ⟨⟨ha,x,y,z'⟩⟩

end AH.Census.Group.Trio
