module

public import Pairing.TrioAlign
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two full coarse bands of protection at each end of the measurement -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "𝒱₀" => (denom q W)

local notation "𝓛₁" => (F.cut i false)
local notation "𝓡₁" => (F.cut j true)

structure Focus (i j : Fin p) (q : ℕ) : Prop where
  left : i.val = 2*q
  right : j.val+1+2*q = p
  order : i ≤ j

local notation "𝓐₁" => (Focus i j q)

variable {F} (z : F.Aligned A K q W m k)
include z

theorem Aligned.aim : ∃ i j : Fin p, Focus i j q := by
  have hp := z.total
  rw [periods,runLength,Nat.add_mul,Nat.mul_assoc] at hp
  have ha := Nat.mul_pos z.counts.live z.counts.many
  refine ⟨⟨2*q,by omega⟩,⟨p-2*q-1,by omega⟩,rfl,?_,?_⟩
  · simp only; omega
  · rw [Fin.le_def]; simp only; omega

theorem Aligned.left (h : 𝓐₁) : (𝓛₁).val = F.offset+2*k+F.edge := by
  rw [F.start,beginAt,h.left,Nat.mul_assoc,z.period]

theorem Aligned.right (h : 𝓐₁) : (𝓡₁).val+F.edge+2*k = F.offset+p*F.period := by
  have he := congrArg (fun i => i*F.period) h.right
  rw [Nat.add_mul,Nat.mul_assoc 2 q,z.period,Nat.succ_mul] at he
  rw [F.finish,beginAt,← he]
  omega

theorem Aligned.short_edge : 8*F.edge ≤ k := by
  have hw := z.counts.long
  have hq := z.counts.many
  have he : 8 ≤ 𝒱₀ :=
    le_trans (by omega : 8 ≤ 2*W) (Nat.le_mul_of_pos_left _ hq)
  exact (Nat.mul_le_mul_right _ he).trans_eq z.divide.symm

theorem Aligned.sheltered (h : 𝓐₁) (hg : 2*Panel.reserve L a ≤ k) (hn : 8*N ≤ k) :
    F.sheltered i j L a k N := by
  have hp := z.short_edge
  have hl := z.left h
  have hr := z.right h
  apply F.margin <;> omega

theorem Aligned.residual (h : 𝓐₁) :
    p*F.period+(𝓛₁).val = (𝓡₁).val+4*k+2*F.edge := by
  have hl := z.left h
  have hr := z.right h
  omega

end AH.Census.Group.Trio
