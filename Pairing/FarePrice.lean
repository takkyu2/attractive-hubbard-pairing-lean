module

public import Pairing.FareTable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Logarithmic increment for the full interacting timed path table -/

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
local notation "R₀" => Route X I A A'
local notation "a₀" => M.a i l
local notation "a₁" => M.a' i l
local notation "x₀" => M.x i
local notation "W₀" => M.weight i l
local notation "b₀" => background A A' δ M.u M.u' M.z M.z' (M.x i)
local notation "q₀" => product a₀ a₁ A A' δ x₀

omit [Fintype X]
def early (f : ι → R₀) (i : ι) := front δ (first A) (M.x i) (f i).1
def late (_M : Table δ A A' ι Y J J') (f : ι → R₀) (i : ι) := rear δ (first A') (f i).1

def graded (η : ℝ) (N : ℕ) (i : ι) (l : Pick Y) (v : R₀) :=
  Accurate (M.a i l) A δ M.u η (M.x i) v.1.2.2.1 ∧
  Accurate (M.a' i l) A' δ M.u' η v.1.2.1 v.1.2.2.2 ∧
  jumps univ v.1.2.2.1 + jumps univ v.1.2.2.2 ≤ N

theorem one_fare (hη : 0 < η) (he : 12*η ≤ 1)
    (hg : M.graded η N i l v) (hv : W₀ v ≠ 0) :
    |Real.log (W₀ v) - (Real.log (q₀ v) + (M.ν-2*Fintype.card I)*Θ - b₀ v.1)| ≤ N*(12*η) :=
  exact_fare hη he hg.1 hg.2.1 hv hg.2.2

variable [Fintype ι] [Fintype Y]
local notation "q₁" => product (M.a i (ℓ i)) (M.a' i (ℓ i)) A A' δ (M.x i) (f₀ i)
local notation "W₁" => Socket.price M.weight M.tolls.graph ℓ f₀
local notation "C₁" => Field.duesOf δ (M.u) (M.early f₀) i
local notation "C₂" => Field.duesOf δ (M.u') (M.late f₀) i
local notation "h₁₁" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ (insert i S)

theorem step_fare (hd : M.tolls.short) (hη : 0 < η) (he : 12*η ≤ 1)
    (hw : singly w) (hi : i ∉ S) (hf : h₁₁) (hg : M.graded η N i (ℓ i) (f₀ i)) :
    |Roll.change W₁ i S - (Real.log q₁ + (M.ν-2*Fintype.card I)*Θ -
      b₀ (f₀ i).1 - ∑ j ∈ S, (C₁ j + C₂ j))| ≤ N*(12*η) := by
  have hq : Roll.change W₁ i S = Real.log (M.weight i (ℓ i) (f₀ i)) -
      ∑ j ∈ S, (C₁ j + C₂ j) := M.tolls.addition hd hw hi hf
  rw [hq,sub_sub_sub_cancel_right]
  exact M.one_fare hη he hg (hf.1 i (mem_insert_self ..))

end Table
end Passage
end AH.Census.Group.Heat.Motion
