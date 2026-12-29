module

public import Pairing.RowTransition
public import Pairing.Panel
public import Pairing.ExteriorSum
import Mathlib.Tactic.Positivity

/-! # The two orientations of a boundary gate -/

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

theorem crossing {α ι : Type} [Fintype ι] {Q : SqR α} {r c : ι → α} {u : α}
    (h : exposure Q r c u ≠ 0) :
    u ∉ Set.range r ∧ ∃ j, Q u (c j) ≠ 0 := by
  unfold exposure at h
  split at h
  · contradiction
  refine ⟨‹_›,?_⟩
  by_contra! he
  simp [he] at h

theorem left_gate (hh : Tiled ℛ Λ A)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (h : exposure M r₁ c₁ z ≠ 0) :
    exposure M r₁ c₁ z ≤ b₀ ∧ ∃ (w : Fin N) (l : Index X I) (a : σ),
      T w = none ∧ z = (gateSlot w l,tail δ l) ∧ (w,head δ l) ∈ foot I T (A a) := by
  obtain ⟨hz,j,hj⟩ := crossing h
  have he (k) : M z (c₁ k) = Λ z (c₁ k) := by
    rw [split_spacetime,Matrix.add_apply,hh.right (fun j e => hz ⟨j,e⟩),zero_add]
  rw [he] at hj
  constructor
  · rw [exposure,ite_eq_right hz,sum_eq_single_of_mem j (mem_univ _) (by
      intro k _ hk
      rw [he]
      by_contra hc
      exact hk (hh.column_inj (((timed ..).single _ _ _ _ (abs_ne_zero.mp hc) hj rfl).2))),he]
    exact entry_bound ht hβ hμ _ _
  obtain ⟨l,hl,h₁,h₂,_⟩ := entry_exact hj
  obtain ⟨w,hw,h₃⟩ := (serviced I T).mp hl
  refine ⟨w,l,j.1,hw,Prod.ext h₃.symm h₁,mem_filter.mpr ⟨mem_univ _,hw,l,?_⟩⟩
  rw [h₃]
  exact (Placed.target_iff (v := (z.1,head δ l)) Λ (hh.valid _) ((timed ..).localTime _ _ hj).2).mpr ⟨j.2,h₂.symm⟩

theorem right_gate (hh : Tiled ℛ Λ A)
    (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t) (h : exposure Mᵀ c₁ r₁ z ≠ 0) :
    exposure Mᵀ c₁ r₁ z ≤ b₀ ∧ ∃ (w : Fin N) (l : Index X I) (a : σ),
      T w = none ∧ z = (gateSlot w l,head δ l) ∧ (w,tail δ l) ∈ foot I T (A a) := by
  obtain ⟨hz,j,hj⟩ := crossing h
  have he (k) : Mᵀ z (r₁ k) = Λ (r₁ k) z := by
    rw [Matrix.transpose_apply,split_spacetime,Matrix.add_apply,hh.left (fun j e => hz ⟨j,e⟩),zero_add]
  rw [he] at hj
  constructor
  · rw [exposure,ite_eq_right hz,sum_eq_single_of_mem j (mem_univ _) (by
      intro k _ hk
      rw [he]
      by_contra hc
      have ht' := timed δ t U μ β T
      exact hk (hh.row_inj ((ht'.single _ _ _ _ (abs_ne_zero.mp hc) hj
        ((ht'.localTime _ _ (abs_ne_zero.mp hc)).1.trans (ht'.localTime _ _ hj).1.symm)).1))),he]
    exact entry_bound ht hβ hμ _ _
  obtain ⟨l,hl,h₁,h₂,_⟩ := entry_exact hj
  obtain ⟨w,hw,h₃⟩ := (serviced I T).mp hl
  refine ⟨w,l,j.1,hw,by rw [h₃]; exact h₂,mem_filter.mpr ⟨mem_univ _,hw,l,?_⟩⟩
  rw [h₃]
  exact (Placed.source_iff (v := ((r₁ j).1,tail δ l)) Λ (hh.valid _) ((timed ..).localTime _ _ hj).2).mpr
    ⟨j.2,Prod.ext rfl h₁.symm⟩

end AH.Sweep.Panel
