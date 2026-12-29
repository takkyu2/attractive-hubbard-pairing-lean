module

public import Pairing.TrioObserve
public import Pairing.ClockInterval
public import Pairing.GuardAcross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact half-open pin intervals for the two central triples of bins -/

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
local notation "𝔊₁" => (F.portion (s := 𝔻₃*q) (r := a*q))
local notation "𝔊₂" => (F.portion (s := 𝔻₃*q+a*q) (r := a*q))

open Heat.Motion Heat.Motion.Passage
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
local notation "𝕡₀" => (pinSlot X I)
local notation "𝔹₄" => (F.bins ∘ Heat.Windows.first 𝕎₈)
local notation "𝔹₅" => (F.bins ∘ Heat.Windows.second 𝕎₈)
local notation "𝔹₆" => (𝔻₃*q + a*q ≤ p)
local notation "𝔹₇" => (𝔻₃*q + a*q + a*q ≤ p)

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem has_two (F : Trio n p) (hp : 0 < p) : twoBins F.bins := by
  let j : Fin p := ⟨0,hp⟩
  refine ⟨(j,some false),(j,none),?_⟩
  simp only [F.first,base,shift,Nat.add_zero]
  have := F.pos
  omega

theorem within (F : Trio n p) (hl : u.val = F.offset)
    (hr : v.val = F.offset+p*F.period) :
    Within X I F.full.indices (𝕡₀ u) (𝕡₀ v) := by
  refine ⟨(pins_strict X I).monotone (by omega),fun x => ?_⟩
  rw [F.mem_full,(pins_strict X I).le_iff_le,(pins_strict X I).lt_iff_lt,
    Fin.le_def,Fin.lt_def,hl,hr]

omit [Fintype X] [Fintype I] [AddCommGroup X] in
include z v₀ in
theorem Views.lengths : 𝔹₆ ∧ 𝔹₇ := by
  have he := z.decompose (flank_eq v₀.room)
  omega

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem Views.bins :
    𝔹₄ = (𝔊₁ (v₀.lengths z).1).bins ∧ 𝔹₅ = (𝔊₂ (v₀.lengths z).2).bins := by
  have he := z.decompose (flank_eq v₀.room)
  exact ⟨F.portion_bins _ (divide_first he),F.portion_bins _ (divide_second he)⟩

end AH.Census.Group.Trio
