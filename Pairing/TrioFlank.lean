module

public import Pairing.TrioFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Allocating two diffusive tails around the central windows -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "ℓ₀" => (runLength A)

variable {c d r s : ℕ}

variable {w : ℕ}
local notation "𝕒₃" => (spanUnits σ)
local notation "𝔸₃" => (blockUnits w σ)

def flank (A a : ℕ) := 2*A+2-a

local notation "𝔻₃" => (flank A a)
local notation "𝔻₄" => (flank 𝔸₃ 𝕒₃)
local notation "𝕎₆" => (runLength A = 𝔻₃+((a+a)+𝔻₃))

theorem flank_size [NeZero w] (hs : 1 ≤ σ) :
    w*w+2 ≤ 𝔻₄ ∧ 3 ≤ 𝔻₄ := by
  have h := (block_units w hs).2
  have := Nat.mul_pos (NeZero.pos w) (NeZero.pos w)
  unfold flank
  omega

theorem flank_eq (h : a ≤ 2*A) : 𝕎₆ := by
  unfold runLength flank
  omega

variable {F} (z : F.Aligned A K q W m k)
include z

theorem Aligned.seam (hu : u.val = F.offset+r*k) (h₁ : 0 < r) (h₂ : r < ℓ₀) :
    ∃ i j : Fin p, (F.bins (i,some true)).stop = u.val ∧
      (F.bins (j,some false)).first = u.val := by
  have hh : r*q < p := z.total.symm ▸ Nat.mul_lt_mul_of_pos_right h₂ z.counts.many
  have hp := Nat.mul_pos h₁ z.counts.many
  let i : Fin p := ⟨r*q-1,by omega⟩
  let j : Fin p := ⟨r*q,hh⟩
  have hi : (i.val+1)*F.period = r*k := by
    rw [show i.val+1 = r*q by dsimp [i]; omega,Nat.mul_assoc,z.period]
  have hj : j.val*F.period = r*k := by
    change r*q*F.period = _
    rw [Nat.mul_assoc,z.period]
  have hx : (F.bins (i,some true)).stop = F.offset+(i.val+1)*F.period := by
    rw [F.last,Nat.succ_mul]
    simp only [base,beginAt,Trio.shift,extent,Trio.period]
    omega
  refine ⟨i,j,hx.trans ((congrArg (F.offset+·) hi).trans hu.symm),?_⟩
  simp only [F.first,base,beginAt,Trio.shift,hj,Nat.add_zero,hu]

end AH.Census.Group.Trio
