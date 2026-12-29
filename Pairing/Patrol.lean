module

public import Pairing.StrongMotion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common scale for motion, fixed targets and adjacent occupants -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I : Type} [Fintype I] {m n j k r l : ℕ} {b c p a q H v w σ A : ℝ}
local notation "d₁" => Fintype.card I
local notation "d₀" => (Fintype.card I:ℝ)

variable {D π s : ℝ}
local notation "𝑍₀" => limitDensity I
local notation "𝑍₁" => Real.exp (8*d₀)
local notation "𝑍₅" => (d₁ = 2 ∨ d₁ = 3)

def watchCost (I : Type) [Fintype I] (m : ℕ) :=
  if Fintype.card I = 2 then Real.exp (-fourth m) else Real.exp (-(m:ℝ))

theorem watchCost_pos (I : Type) [Fintype I] (m : ℕ) : 0 < watchCost I m := by
  unfold watchCost
  split <;> exact Real.exp_pos _

structure Patrol (I : Type) [Fintype I] (m : ℕ) (σ D c a : ℝ) : Prop where
  broad : Broad I m σ D
  high : 62 ≤ (m:ℝ)
  dim : Fintype.card I = 2 ∨ Fintype.card I = 3
  region : 0 ≤ c
  probes : 0 ≤ a
  pair : c*(limitDensity I)^2*29^3*(m:ℝ)^((0+2)+30) ≤ Real.exp (fourth m)
  point : a*(limitDensity I)*29^3*(m:ℝ)^((0+1)+30) ≤ Real.exp (fourth m)
  pair₃ : c*(limitDensity I)^2*29^3*(m:ℝ)^((0+2)+30) ≤ Real.exp m
  point₃ : a*(limitDensity I)*29^3*(m:ℝ)^((0+1)+30) ≤ Real.exp m
  motion : c*(limitDensity I)*Real.exp (8*(Fintype.card I:ℝ))*(m:ℝ)^(0+1) ≤ Real.exp m

theorem patrol_zone (hd : 𝑍₅) (hc : 0 ≤ c) (ha : 0 ≤ a) (D : ℝ) :
    ∀ᶠ m in atTop, ∀ σ, zone m σ → Patrol I m σ D c a := by
  filter_upwards [broad_scales I D,nat_event 62,
    fourth_event (c*𝑍₀^2*29^3) ((0+2)+30),fourth_event (a*𝑍₀*29^3) ((0+1)+30),
    pow_event (c*𝑍₀^2*29^3) ((0+2)+30),pow_event (a*𝑍₀*29^3) ((0+1)+30),
    pow_event (c*𝑍₀*𝑍₁) (0+1)] with j hj hn hp ht hq hu hm y hy
  exact ⟨hj y hy,hn,hd,hc,ha,hp,ht,hq,hu,hm⟩

end AH.Census.Group.Heat.Motion
