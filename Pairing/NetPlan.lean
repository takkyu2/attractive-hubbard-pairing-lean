module

public import Pairing.ScopeRead
public import Pairing.ScopeGroup
public import Pairing.ClockSpot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Four contact readings from a single middle site -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess Wick.Clock

variable {I X V : Type} [Fintype I] [Fintype V] [AddCommGroup X]
    {δ : I → X} {f g : V → ℕ} {u v : V → ℝ}
    {z : X} {a b : Word V I} {σ : ℝ}
local notation "𝓑" => (Bool × Bool)

structure NetPlan (I X V : Type) where
  clock : V → ℕ
  ticks : V → ℝ
  path : Word V I → Word V I → Word V I
  shift : Word V I → Word V I → X
  origin : X ≃ X

local notation "𝓐" => (NetPlan I X V)

def centered (z : X) : X ≃ X where
  toFun x := x-z
  invFun x := x+z
  left_inv := fun x => sub_add_cancel x z
  right_inv := fun x => add_sub_cancel_right x z

def reflected (z : X) : X ≃ X where
  toFun x := z-x
  invFun x := z-x
  left_inv := fun x => sub_sub_cancel z x
  right_inv := fun x => sub_sub_cancel z x

def NetPlan.select (δ : I → X) (f g : V → ℕ) (u v : V → ℝ) (z : X) : 𝓑 → 𝓐
  | (false,false) => ⟨f,u,fun a _ => a,fun a _ => -dest δ a,centered z⟩
  | (false,true) => ⟨opposite f,u,fun a _ => a,fun _ _ => 0,reflected z⟩
  | (true,false) => ⟨g,v,fun _ b => b,fun _ _ => 0,centered z⟩
  | (true,true) => ⟨opposite g,v,fun _ b => b,fun _ b => -dest δ b,reflected z⟩

structure NetPlan.Valid (u v : V → ℝ) (σ : ℝ) (a : 𝓐) : Prop where
  order : Function.Injective a.clock
  nonneg : ∀ j, 0 ≤ a.ticks j
  small : ∀ j, a.ticks j ≤ 1
  read : Motion.samples a.path u v a.ticks
  positive : 0 < ∑ j, a.ticks j
  width : (∑ j, a.ticks j) ≤ 4*σ^2

end AH.Census.Group
