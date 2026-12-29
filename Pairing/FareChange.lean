module

public import Pairing.FarePrice
public import Pairing.FieldStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A deterministic price test from the two time intervals and the moving strips -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "ℓ" => line r w
local notation "Θ" => ((∑ b, M.u b) + (∑ b, M.u' b))

variable [Fintype ι] [Fintype Y]
local notation "q₁" => product (M.a i (ℓ i)) (M.a' i (ℓ i)) A A' δ (M.x i) (f₀ i)
local notation "W₁" => Socket.price M.weight M.tolls.graph ℓ f₀
local notation "h₁₁" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ (insert i S)

local notation "z₁" => Field.cost δ M.ν M.u M.z (M.early f₀) i S
local notation "z₂" => Field.cost δ M.ν M.u' M.z' (M.late f₀) i S

omit [Fintype X]

theorem step_cost (hd : M.tolls.short) (hη : 0 < η) (he : 12*η ≤ 1)
    (hw : singly w) (hi : i ∉ S) (hf : h₁₁) (hg : M.graded η N i (ℓ i) (f₀ i)) :
    |Roll.change W₁ i S - (Real.log q₁ + z₁ + z₂)| ≤ N*(12*η) := by
  have h := M.step_fare hd hη he hw hi hf hg
  rw [sum_add_distrib] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  simp only [Field.cost,background,early,late]
  ring

theorem price_test (hd : M.tolls.short) (hη : 0 < η) (he : 12*η ≤ 1)
    (hw : singly w) (hi : i ∉ S) (hf : h₁₁) (hg : M.graded η N i (ℓ i) (f₀ i))
    {L L₁ L₂ E E₁ E₂ : ℝ}
    (hm : |L - (Real.log q₁ + L₁ + L₂)| ≤ E)
    (ha : |L₁ - z₁| ≤ E₁) (hb : |L₂ - z₂| ≤ E₂) :
    |L - Roll.change W₁ i S| ≤ E + E₁ + E₂ + N*(12*η) := by
  have h := M.step_cost hd hη he hw hi hf hg
  rw [abs_le] at hm ha hb h ⊢
  constructor <;> linarith only [hm,ha,hb,h]

end Table
end Passage
end AH.Census.Group.Heat.Motion
