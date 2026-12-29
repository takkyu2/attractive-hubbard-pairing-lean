module

public import Pairing.TrioSizes
public import Pairing.TrioBands
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact alignment of the period grid with coarse and fine Trotter times -/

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
local notation "𝒱₀" => (denom q W)
local notation "𝒜₀" => (Sizes A K q W)

local notation "𝓊₀" => (F.offset+p*F.period)

structure Aligned (F : Trio n p) (A K q W m k : ℕ) : Prop where
  counts : Sizes A K q W
  total : p = periods A q
  divide : k = denom q W*F.edge
  center : F.core+2*F.edge = W*F.edge
  mesh : side n = side m*k

theorem Sizes.make (s : 𝒜₀) (hn : side n = side m*k) (hk : 0 < k)
    (hd : 𝒱₀ ∣ k) (hb : b+ℓ₀*k ≤ side n) :
    ∃ F : Trio n (periods A q), F.offset = b ∧ F.Aligned A K q W m k := by
  obtain ⟨e,he⟩ := hd
  have h₁ : 0 < e := Nat.pos_of_mul_pos_left (he ▸ hk : 0 < denom q W * e)
  have h₂ : e ≤ (W-2)*e := Nat.le_mul_of_pos_left _ (by have := s.long; omega)
  have h₃ : (W-2)*e+2*e = W*e := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by have := s.long; omega)]
  have hp : 4*e+2*((W-2)*e) = 2*W*e := by
    rw [Nat.mul_assoc 2 W]
    omega
  have hstop : b+periods A q*(4*e+2*((W-2)*e)) ≤ side n := by
    rw [hp,periods,Nat.mul_assoc ℓ₀ q,← Nat.mul_assoc q]
    rw [he] at hb
    exact hb
  exact ⟨⟨b,e,(W-2)*e,h₁,h₂,hstop⟩,rfl,s,rfl,he,h₃,hn⟩

variable {F} (z : F.Aligned A K q W m k)
include z

theorem Aligned.pos : 0 < k := z.divide.symm ▸ Nat.mul_pos z.counts.denom_pos F.pos

theorem Aligned.period : q*F.period = k := by
  have he : F.period = 2*W*F.edge := by
    rw [Trio.period,Nat.mul_assoc 2 W,← z.center]
    ring
  rw [he,← Nat.mul_assoc]
  exact z.divide.symm

theorem Aligned.width : p*F.period = ℓ₀*k := by
  apply (congrArg (fun i => i*F.period) z.total).trans
  dsimp only [periods]
  rw [Nat.mul_assoc,z.period]

theorem Aligned.rows : F.strips k ≤ ℓ₀+1 := by
  have hk := z.pos
  have hh : (𝓊₀-1)/k ≤ 𝓊₀/k := Nat.div_le_div_right (Nat.sub_le _ 1)
  rw [z.width,Nat.mul_comm ℓ₀ k,Nat.add_mul_div_left _ _ hk] at hh
  unfold strips
  rw [z.width,Nat.mul_comm ℓ₀ k]
  omega

end AH.Census.Group.Trio
