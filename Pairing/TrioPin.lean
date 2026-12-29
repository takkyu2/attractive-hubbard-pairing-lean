module

public import Pairing.TrioHalves
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact pin geometry for the split and its two subribbons -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}

variable {c d r s : ℕ}

variable {w : ℕ}
local notation "𝔻₃" => (flank A a)

variable {F} (z : F.Aligned A K q W m k) (v₀ : Views F i j k A a)
local notation "𝕎₈" => (z.partition (flank_eq v₀.room))
local notation "𝕋₇" => v₀.start.row
local notation "𝕋₈" => v₀.middle.row
local notation "𝕋₉" => v₀.finish.row

open Heat.Motion Heat.Motion.Passage
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
local notation "𝕡₀" => (pinSlot X I)
local notation "𝕡₁" => (𝕡₀ 𝕋₇)
local notation "𝕡₂" => (𝕡₀ 𝕋₈)
local notation "𝕡₃" => (𝕡₀ 𝕋₉)
local notation "𝔹₄" => (F.bins ∘ Heat.Windows.first 𝕎₈)
local notation "𝔹₅" => (F.bins ∘ Heat.Windows.second 𝕎₈)

local notation "𝔽₀" => ((F.portion (And.left (Views.lengths z v₀))))
local notation "𝔽₁" => ((F.portion (And.right (Views.lengths z v₀))))
local notation "𝔽₂" => (Bin.indices (Trio.full 𝔽₀))
local notation "𝔽₃" => (Bin.indices (Trio.full 𝔽₁))

theorem Views.cover :
    Within X I 𝔽₂ 𝕡₁ 𝕡₂ ∧ Within X I 𝔽₃ 𝕡₂ 𝕡₃ := by
  constructor
  · apply Trio.within
    · change (𝕋₇).val = F.offset+𝔻₃*q*F.period
      rw [Nat.mul_assoc,z.period,v₀.start.position]
    · change (𝕋₈).val = F.offset+𝔻₃*q*F.period+a*q*F.period
      rw [Nat.mul_assoc,Nat.mul_assoc a q,z.period,v₀.middle.position,Nat.add_mul,Nat.add_assoc]
  apply Trio.within
  · change (𝕋₈).val = F.offset+(𝔻₃*q+a*q)*F.period
    rw [← Nat.add_mul,Nat.mul_assoc,z.period,v₀.middle.position]
  · change (𝕋₉).val = F.offset+(𝔻₃*q+a*q)*F.period+a*q*F.period
    rw [← Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc a q,z.period,v₀.finish.position,
      ← Nat.add_assoc, Nat.add_mul,Nat.add_assoc]

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem Views.ribbons (ha : 0 < a) (hl : 0 < L) (he : L ≤ F.edge) :
    Ribbon 𝔽₂ 𝔹₄ L ∧ Ribbon 𝔽₃ 𝔹₅ L ∧ twoBins 𝔹₄ ∧ twoBins 𝔹₅ := by
  rw [(v₀.bins z).1,(v₀.bins z).2]
  have hp := Nat.mul_pos ha z.counts.many
  exact ⟨Trio.ribbon _ hl he,Trio.ribbon _ hl he,has_two _ hp,has_two _ hp⟩

end AH.Census.Group.Trio
