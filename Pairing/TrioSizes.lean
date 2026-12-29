module

public import Pairing.TrioTiming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Refinement counts fixed before the hopping ratio and before the volume -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Records Sweep Wick.Clock Sweep.Panel

variable {n p L : ℕ} (F : Trio n p)
  {i j : Fin p} {u v : Fin (side n)} {x y : Slot p} {t : Bool}

open Filter Topology
variable {A q W K m a b h k M N Z : ℕ} {τ ε σ θ u₀ Y : ℝ}
local notation "q₀" => (q:ℝ)
local notation "ω₀" => (W:ℝ)

def runLength (A : ℕ) := 4*A+4
def periods (A q : ℕ) := runLength A*q
def denom (q W : ℕ) := q*(2*W)
def schedule (A : ℕ) : ℝ := 3*runLength A
def bottom (q W : ℕ) : ℝ := 1/((q:ℝ)*W)

structure Sizes (A K q W : ℕ) : Prop where
  live : 0 < A
  many : 0 < q
  long : 4 ≤ W
  low : periods A q*3 ≤ 2^K
  high : 2^K ≤ 4*periods A q
  edge : 4*(2^K)^2*periods A q ≤ W

local notation "ℓ₀" => (runLength A)
local notation "𝒜₀" => (Sizes A K q W)
local notation "𝔏₀" => (bottom q W)
local notation "𝒱₀" => (denom q W)

theorem choose_sizes (hA : 0 < A) (hK : 3*(3*ℓ₀) ≤ 2^K) :
    ∃ q W, Sizes A K q W ∧ 2^K/(3*ℓ₀) = q := by
  let q := 2^K/(3*ℓ₀)
  have hl : 0 < ℓ₀ := by unfold runLength; omega
  have h3 : 3 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 3*ℓ₀)).mpr hK
  have hq : 0 < q := by omega
  refine ⟨q,4+4*(2^K)^2*periods A q,⟨hA,hq,by omega,?_,?_,by omega⟩,rfl⟩
  · have ht : q*(3*ℓ₀) ≤ 2^K := (Nat.le_div_iff_mul_le (by omega : 0 < 3*ℓ₀)).mp le_rfl
    rw [periods,show ℓ₀*q*3 = q*(3*ℓ₀) by ring]
    exact ht
  have hh : 2^K < (q+1)*(3*ℓ₀) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 3*ℓ₀)).mp (Nat.lt_succ_self _)
  rw [show (q+1)*(3*ℓ₀) = ((q+1)*3)*ℓ₀ by ring] at hh
  rw [periods,show 4*(ℓ₀*q) = (4*q)*ℓ₀ by ring]
  exact hh.le.trans (Nat.mul_le_mul_right _ (by omega))

theorem Sizes.rate (hs : 𝒜₀) : 0 < 𝔏₀ ∧ 𝔏₀ ≤ 1 := by
  have hq : 1 ≤ q₀ := by exact_mod_cast hs.many
  have hw : 1 ≤ ω₀ := by exact_mod_cast (by have := hs.long; omega : 1 ≤ W)
  have h₁ := one_le_mul_of_one_le_of_one_le hq hw
  unfold bottom
  exact ⟨by positivity,(div_le_one (by positivity)).mpr h₁⟩

theorem Sizes.denom_pos (hs : 𝒜₀) : 0 < 𝒱₀ := by
  have := hs.many
  have hw : 0 < W := by have := hs.long; omega
  unfold denom; positivity

end AH.Census.Group.Trio
