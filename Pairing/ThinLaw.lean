module

public import Pairing.ThinCapacity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One preliminary draw supplies the marks and leaves the inverse threshold law intact -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}
variable (hp : Allowed p)

variable {Λ : Type} {ν : Mean Λ} {α : Λ → I → Bool} {π : I → C}
    {U : Ω → C → Finset I} {A : Ω → Finset I} {Y : Ω → Finset C}

variable {o : Ω} {c : C} {x : I → Bool} {V : Finset I}
local notation "Q₂" => neighbors d r π A

def frequency (H M : ℝ) := 4*H/M

theorem frequency_ok (hh : 0 < H) (hm : 4*H ≤ M) : Allowed (frequency H M) := by
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hm
  exact ⟨by unfold frequency; positivity,(div_le_one hp).mpr hm⟩

omit [Fintype I] in
theorem prepared (hh : 0 < H) (hm : 4*H ≤ M)
    (h₁ : U o c ⊆ A o) (h₂ : M ≤ ((U o c).card:ℝ)) (h₃ : ((Q₂ o c).card:ℝ) ≤ κ*M) :
    Ready d r π A U (frequency H M) H H (limit κ H) o c := by
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hn := (frequency_ok hh hm).1
  have he : frequency H M * M = 4*H := div_mul_cancel₀ _ hp.ne'
  refine ⟨h₁,le_trans ?_ (mul_le_mul_of_nonneg_left h₂ hn),?_⟩
  · linarith only [he]
  have ht := mul_le_mul_of_nonneg_left h₃ hn
  rw [mul_left_comm,he] at ht
  unfold limit
  linarith only [ht,Nat.le_ceil ((8*κ+2)*H)]

open Fibre.Lane Cubic.RayPath

variable {R : Type} [Fintype R] [DecidableEq R] {m : ℕ} [NeZero m]

def both (I R : Type) [Fintype I] [Fintype R] [DecidableEq R]
    (m : ℕ) [NeZero m] (hp : Allowed p) : Mean ((R → Fin m) × (I → Bool)) :=
  Edition.mixLaw (law I hp) (fair (R → Fin m))

theorem trials : independent (both I R m hp) hp Prod.snd := by
  intro F
  exact (fair (R → Fin m)).const ((law I hp) F)

theorem thresholds : fairTable (both I R m hp) Prod.fst := fairTable.first _

end AH.Thinning
