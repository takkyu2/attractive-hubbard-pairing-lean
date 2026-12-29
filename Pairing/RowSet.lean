module

public import Pairing.PinEdit

/-! # Recover the original row set from the covered columns and the changed sites -/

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

variable {τ : Type}  {T' : Record X N}
  {A' : τ → Placed (Depth N (width X I)) X} {a : I}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "M₁" => spacetime δ t U μ β a T
local notation "M₂" => spacetime δ t U μ β a T'
local notation "r₁" => origin Λ A
local notation "r₂" => origin Λ₂ A'
local notation "c₁" => position Λ A
local notation "c₂" => position Λ₂ A'


variable {χ : Node X I N → ℝ} {L k : ℕ}

theorem row_subset (hh : Tiled ℛ Λ A) (hh' : Tiled ℛ₂ Λ₂ A')
    (hp : deep δ T' r₂ c₂ L k χ) (hc : Set.range c₁ ⊆ Set.range c₂)
    (g : sameClock T T') (hd : changesIn I T T' χ) :
    Set.range r₁ ⊆ Set.range r₂ := by
  rintro _ ⟨u,rfl⟩
  by_cases he : χ (r₁ u) = 0
  · exact (hp.inside _ he).1
  obtain ⟨j,hj⟩ := Placed.witness Λ (hh.valid u.1) u.2
  let v : Labels Λ A := ⟨u.1,j⟩
  change backbone ℛ (r₁ u) (c₁ v) ≠ 0 at hj
  obtain ⟨w,hw⟩ := hc (Set.mem_range_self v)
  have hf (p : Bool) : atPin ℛ (r₁ u).1 (r₁ u).2 p ↔ atPin ℛ₂ (r₁ u).1 (r₁ u).2 p :=
    ⟨hd.keep he,(hd.swap g).keep he⟩
  by_contra hn
  have hz := hh'.right (u := r₁ u) (fun i hi => hn ⟨i,hi⟩) w
  rw [hw] at hz
  apply hj
  simp only [backbone,Matrix.of_apply,hf] at hz ⊢
  exact hz

end AH.Sweep.Panel
