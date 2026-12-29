module

public import Pairing.PairLog
public import Pairing.TollAdd
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The interacting table built out of one-particle microscopic routes -/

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

structure Table (δ : I → X) (A : B → Bin n) (A' : C → Bin n) (ι Y J J' : Type) where
  x : ι → X
  y : Y → X
  mid : Bool → X
  u : B → ℝ
  u' : C → ℝ
  z : B → X → ℝ
  z' : C → X → ℝ
  ν : ℝ
  phys : Physical u u' z z'
  a : ι → Pick Y → Dial n X J
  a' : ι → Pick Y → Dial n X J'
  keep : ι → Pick Y → Route X I A A' → Prop
  range : ι → ι → ℕ
  symm : ∀ i j, range i j = range j i
  reach : ℕ

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "Θ" => ((∑ b, M.u b) + (∑ b, M.u' b))
local notation "ℰ" => Real.exp (M.ν*Θ)
local notation "R₀" => Route X I A A'
local notation "x₀" => M.x i
local notation "y₀" => M.y l.y
local notation "g₀" => M.keep i l

def weight (i : ι) (l : Pick Y) :=
  fare (M.a i l) (M.a' i l) A A' δ M.u M.u' M.z M.z' (fun _ _ _ => True) (fun _ _ _ => True)
    (M.x i) (M.y l.y) M.mid l.s (M.keep i l) M.ν

def base (i : ι) (l : Pick Y) :=
  debit (pay δ M.u M.u' (fun _ _ _ => True) (fun _ _ _ => True) (M.x i) (M.y l.y) M.mid l.s)
    (timed (M.a i l) (M.a' i l) A A' δ (M.x i))
    (rebate A A' δ M.u M.u' M.z M.z' (M.x i) (M.keep i l))

def tolls : Tolls ι Y R₀ where
  W := M.weight
  range := M.range
  symm := M.symm
  reach := M.reach
  clear i j v w := joint δ (first A) (first A') (M.x i) (M.x j) v.1 w.1
  flip _ _ _ _ := joint.flip
  cost i j v w := duet δ (first A) (first A') M.u M.u' (M.x i) (M.x j) v.1 w.1
  even _ _ _ _ := duet_even
  nn _ _ _ _ := duet_nn M.phys.left M.phys.right

omit [Fintype X] in
theorem nonneg (i : ι) (l : Pick Y) (v : R₀) : 0 ≤ M.weight i l v := M.phys.nn _

theorem weight_sum (i : ι) (l : Pick Y) :
    (∑ v, M.weight i l v) = ℰ * ∑ v, M.base i l v := fare_sum

omit [Fintype X] in
theorem supported (hv : M.weight i l v ≠ 0) :
    g₀ v ∧ middle M.mid v.1.1 v.1.2.1 l.s ∧ dest δ v.1.2.2.1 = v.1.1 - x₀ ∧
      dest δ v.1.2.2.2 = y₀ - v.1.2.1 := by
  obtain ⟨_,h,h',⟨_,h₁⟩,_,h₂⟩ := ticket hv
  exact ⟨h,h',h₁,h₂⟩

end Table
end Passage
end AH.Census.Group.Heat.Motion
