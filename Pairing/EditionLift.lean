module

public import Pairing.EditionMarks
public import Pairing.GateMix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extend sparse sets by the actual threshold table and arbitrary extra coins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray Fibre.Lane

variable {C Ω Λ Δ R : Type} {μ : Mean Ω} {ν : Mean Λ} {η : Mean Δ}
    {ρ : C → C → ℕ} {X : Ω → Finset C} {Y : Λ → Finset C} {Z : Δ → Finset C}
    {f : Ω → Λ} {p : ℝ}

theorem Rare.pull (h : Rare ν ρ Y p) (hm : ∀ F, μ (fun x => F (f x)) = ν F) :
    Rare μ ρ (fun x => Y (f x)) p := by
  obtain ⟨E,k,hc,hj⟩ := h
  refine ⟨fun x => E (f x),k,⟨fun x => hc.bound _,fun x => hc.covers _⟩,?_⟩
  exact fun S hs => (hm (seen E S)).trans_le (hj S hs)

theorem Rare.withDraw (h : Rare μ ρ X p) (ν : Mean Λ) :
    Rare (Edition.mixLaw ν μ) ρ (fun z => X z.1) p := by
  refine h.pull (f := Prod.fst) fun F => ?_
  exact μ.congr fun x => ν.const (F x)

variable {m : ℕ} [NeZero m] [Fintype R] [DecidableEq R]
  {σ : Λ → R → Fin m} {V : Gate.Draws m R Ω → Finset C}

open Cubic.RayPath

def fairTable (ν : Mean Λ) (σ : Λ → R → Fin m) :=
  ∀ F, ν (fun x => F (σ x)) = fair (R → Fin m) F

theorem Rare.withTable (h : Rare (Gate.choose μ m R) ρ V p)
    (ht : fairTable ν σ) : Rare (Edition.mixLaw ν μ) ρ (fun z => V (z.1,σ z.2)) p := by
  refine h.pull (f := fun z : Ω × Λ => (z.1,σ z.2)) fun F => ?_
  exact μ.congr fun x => ht fun t => F (x,t)

theorem fairTable.first (ν : Mean Λ) :
    fairTable (Edition.mixLaw ν (fair (R → Fin m))) Prod.fst := by
  intro F
  exact (fair (R → Fin m)).congr fun z => ν.const (F z)

end AH.Veil
