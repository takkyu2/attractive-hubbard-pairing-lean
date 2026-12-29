module

public import Pairing.ContactGate
public import Pairing.ExteriorGate
public import Pairing.GateCard
import Mathlib.Tactic.Positivity

/-! # Boundary contacts use only gates incident to the observed sites -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

open Wick.Patch GibbsTrace
variable [Fintype σ] {i : I} {z : Point X I N}
local notation "M" => spacetime δ t U μ β i T
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "b₀" => (dt N * (β*t))

variable {S : Finset (Fin N)} {V : Finset X}

def gates (V : Finset X) (w : Index X I → X) :=
  univ.filter fun l => w l ∈ V

theorem gates_size (δ : I → X) (w : Index X I → X) (hw : w = head δ ∨ w = tail δ) (V : Finset X) :
    (gates V w).card ≤ V.card * (2*Fintype.card I+1) := by
  have h := gate_count δ w hw (fun _ => (0 : Fin 1)) id (fun _ _ _ he => he)
    (gates V w) (univ ×ˢ V) (fun _ h => mem_product.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  simpa only [card_product,card_univ,Fintype.card_fin,one_mul] using h

def Footprint (I : Type) [Fintype I] (T : Record X N)
    (A : σ → Placed (Depth N (width X I)) X) (S : Finset (Fin N)) (V : Finset X) :=
  ∀ j, foot I T (A j) ⊆ S ×ˢ V

theorem contacts (hh : Tiled ℛ Λ A) (hs : Footprint I T A S V)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) :
    Contact T (exposure M r₁ c₁) S (gates V (head δ)) (tail δ) b₀ ∧
    Contact T (exposure Mᵀ c₁ r₁) S (gates V (tail δ)) (head δ) b₀ := by
  have ha : 0 ≤ b₀ := by unfold dt; positivity
  constructor
  · refine ⟨fun _ => exp_nn ..,ha,fun z h => ?_⟩
    obtain ⟨hb,w,l,j,hw,hz,hf⟩ := left_gate hh ht hβ hμ h
    obtain ⟨hs,hv⟩ := mem_product.mp (hs j hf)
    exact ⟨hb,l,mem_filter.mpr ⟨mem_univ _,hv⟩,w,hs,hw,hz⟩
  refine ⟨fun _ => exp_nn ..,ha,fun z h => ?_⟩
  obtain ⟨hb,w,l,j,hw,hz,hf⟩ := right_gate hh ht hβ hμ h
  obtain ⟨hs,hv⟩ := mem_product.mp (hs j hf)
  exact ⟨hb,l,mem_filter.mpr ⟨mem_univ _,hv⟩,w,hs,hw,hz⟩

end AH.Sweep.Panel
