module

public import Pairing.MoveCurrent
public import Pairing.GridSlope
import Mathlib.Tactic.Ring

/-! # Normalization of the current for the actual clock representation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Panel GibbsTrace

variable {X I : Type} [AddCommGroup X] {δ : I → X} {l : ℕ}
open Wick Wick.Clock Records

variable [Fintype X] {n : ℕ} (i : I)

theorem tangent_edit (hd : Simple δ) (P : Fin (n+1) → Row X) :
    tangent δ i (sparse P) = edit (Row.x ∘ P) (Row.y ∘ P)
      (fun j => flow δ i (P j).y (P j).x * (P j).b) := by
  ext ⟨j,x⟩ ⟨k,y⟩
  rw [tangent,currentMatrix,Matrix.of_apply,sparse,Wick.Clock.row,free_entry,edit,injectRows,diagonal_mul]
  simp only [pick,gather,Matrix.of_apply,atSite,Function.comp_apply]
  by_cases he : (P j).y = x
  · subst x
    by_cases hh : (j,(P j).x) = (k,y)
    · have hv : (P j).x = y := congrArg Prod.snd hh
      subst y
      by_cases hf : (P j).y = (P j).x
      · simp [hf,flow_self hd]
      simp [hh,hf]
    by_cases hf : (P j).y = y
    · simp [hh,hf,flow_self hd]
    simp [hf,hh]
  by_cases hf : x = y
  · subst y; simp [he,flow_self hd]
  simp [he,hf]

variable [Fintype I] (t U μ β : ℝ)

omit [Fintype X] [Fintype I] in
theorem drive_speed (hd : Simple δ) (v : ℝ) (e : Index X I) :
    flow δ i (tail δ e) (head δ e) * (v * Sweep.rate t μ β e) = β * (v * speed t i e) := by
  cases e with
  | inr x => simp [tail,head,flow_self hd,speed]
  | inl a =>
    simp only [tail,head,Sweep.rate,speed,Sum.elim_inl,flow_arc hd,Strong.direction]
    split_ifs <;> ring

theorem score_current (hd : Simple δ) (T : Record X n) :
    Flux.observe (spacetime δ t U μ β i T) (tangent δ i (spacetime δ t U μ β i T)) =
      β * score δ t U μ β i T := by
  let P := padded 0 (fun j => program δ t U μ β i (dt n) (T j))
  rw [score_readout,Flux.observe]
  change ((sparse P)⁻¹ * tangent δ i (sparse P)).trace =
    β * ∑ j, (P j).c * (sparse P)⁻¹ (j,(P j).x) (j,(P j).y)
  rw [tangent_edit i hd,edit_trace,Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_assoc]
  simp only [Function.comp_apply]
  congr 1
  rcases stamp_cases s with rfl|⟨u,k,rfl⟩
  · simp [P,padded_first,waitAt]
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [show clock u (Fin.last (width X I)) = tick (width X I) u from rfl]
    simp [P,padded_tick,waitAt]
  have hp : P (clock u j.castSucc) = program δ t U μ β i (dt n) (T u) j := padded_row ..
  rw [hp]
  cases T u with
  | none => exact drive_speed i t (μ+U/2) β hd _ _
  | some p =>
    simp only [program]
    split
    · unfold stop; split <;> simp [jump,flow_self hd]
    simp [waitAt]

end AH.Sweep.Beacon
