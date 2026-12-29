module

public import Pairing.BeforeMinor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The first shear and the free row preceding each stage -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep
open GibbsTrace Wick Records Wire Wick.Clock Matrix

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    (δ : I → X) (t U μ β : ℝ) (i : I) {N n : ℕ}
    {r : Stamp N (width X I)} {v : Fin N} {T : Record X N} {x y : X}
local notation "𝓣" => (pinSlot X I v)
local notation "𝓟" => (padded 0 (fun j => program δ t U μ β i (dt N) (T j)))
local notation "𝓐" => (spacetime δ t U μ β i)

def firstSite := head δ (order X I (start X I))

theorem just_before (v : Fin N) :
    ∃ r : Stamp N (width X I), (r = 0 ∨ ∃ w, r = tick (width X I) w) ∧
      r.val + 1 = (pinSlot X I v).val := by
  by_cases he : v.val = 0
  · exact ⟨0,.inl rfl,by simp [pinSlot,clock,finProdFinEquiv_apply_val,start,he]⟩
  let w : Fin N := ⟨v.val-1,by omega⟩
  have hw : w.val+1 = v.val := by unfold w; simp; omega
  exact ⟨_,.inr ⟨w,rfl⟩,(tick_span hw).2⟩

theorem pin_entrance (x : X) (hr : r = 0 ∨ ∃ w, r = tick (width X I) w)
    (h : r.val+1 = (𝓣).val) (hy : firstSite δ ≠ y) (ht : T v ≠ some (y,false)) :
    (𝓐 T).adjugate (𝓣,x) (𝓣,y) = (𝓐 T).adjugate (r,x) (r,y) := by
  have hu : 𝓟 r = waitAt 0 := by
    rcases hr with rfl|⟨w,rfl⟩
    · exact padded_first ..
    exact padded_tick ..
  refine before_minor 𝓟 0 x y hu h (unit_column 𝓟 y h ?_)
  rw [pinSlot,padded_row]
  cases hv : T v with
  | none => exact .inl ⟨rfl,hy⟩
  | some a =>
    obtain ⟨z,b⟩ := a
    by_cases hz : z = y
    · subst z
      cases b
      · exact (ht hv).elim
      exact .inr ⟨y,by simp [program,stop]⟩
    cases b
    · exact .inl (by simp [program,stop,hz])
    exact .inr ⟨z,by simp [program,stop]⟩

end AH.Sweep
