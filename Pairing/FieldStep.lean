module

public import Pairing.GasPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single-site change read from two independently binned bit fields -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Sweep Wick.Clock Sweep.Panel Wire Function

namespace Field

variable {X I J C B ι : Type} [AddCommGroup X]
    {δ : I → X} {e : J ↪ X} {F : J → C} {c : C} {x y : X}
    {u v : Bits J} {ν τ : ℝ}

variable [Fintype B] [Fintype I] {r : B → ℝ} {z : B → X → ℝ} {p q : B → X}

variable {n : ℕ} [Fintype J] {A : B → Bin n}
    {w : ι → B → X} {i : ι} {S : Finset ι} {a a' : B → Bits J} {l l' ε ε' : ℝ}

def cost (δ : I → X) (ν : ℝ) (r : B → ℝ) (z : B → X → ℝ) (w : ι → B → X) (i : ι)
    (S : Finset ι) :=
  (ν-2*Fintype.card I)*(∑ b, r b) - bill δ r z (w i) - ∑ j ∈ S, duesOf δ r w i j

def seen (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (A : B → Bin n)
    (ν τ : ℝ) (z : B → X → ℝ) (w : ι → B → X) (S : Finset ι) (l ε : ℝ) :=
  ∃ a, samples e F c z w S a ∧ |l - binned e δ F c A a ν τ| ≤ ε

theorem step (hd : Simple δ) (hi : i ∉ S)
    (hx : ∀ b, Interior e δ F c (w i b)) (hr : ∀ b, r b = duration (A b).indices τ)
    (ha : seen e δ F c A ν τ z w S l ε)
    (hb : seen e δ F c A ν τ z w (insert i S) l' ε') :
    |l' - l - cost δ ν r z w i S| ≤ ε' + ε := by
  obtain ⟨a,ha,h₁⟩ := ha
  obtain ⟨a',hb,h₂⟩ := hb
  rw [cost,← total hd hi hx hr ha hb,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add h₂ h₁)

end Field
end AH.Census.Group
