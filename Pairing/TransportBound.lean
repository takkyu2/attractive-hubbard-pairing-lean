module

public import Pairing.FineTransport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Solving the scalar estimate on the transport rectangle -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep

open Wick.Clock GibbsTrace
variable {X : Type} [Fintype X] {n d : ℕ} {R : Pins n X}
  {A L : SqR (Grid n X)} {b C c D : ℝ} {F H : Fin (n+1) → Prop}
  {s u s₀ u₀ : Fin (n+1)}

variable (h : Transport A L R F H d b c)
include h

theorem Transport.bound (hb : 4*d*b ≤ 1) (hs : F s) (hu : H u)
    (hs₀ : F s₀) (hu₀ : H u₀) (hD : ∀ x y, |A⁻¹ (s₀,x) (u₀,y)| ≤ D)
    (x y : X) : |A⁻¹ (s,x) (u,y)| ≤ |A⁻¹ (s₀,x) (u₀,y)| + 2*d*(c + b*(2*(D+2*d*c))) := by
  let S := univ.filter fun z : Grid n X × Grid n X => F z.1.1 ∧ H z.2.1
  have hm (i j) (hi : F i) (hj : H j) (x y : X) : ((i,x),(j,y)) ∈ S :=
    mem_filter.mpr ⟨mem_univ _,hi,hj⟩
  obtain ⟨⟨⟨k,a⟩,l,e⟩,hk,hh⟩ :=
    exists_max_image S (fun z => |A⁻¹ z.1 z.2|) ⟨_,hm s u hs hu x y⟩
  have hl : within F H A⁻¹ |A⁻¹ (k,a) (l,e)| :=
    fun i j hi hj v w => hh _ (hm i j hi hj v w)
  obtain ⟨hf,hg⟩ := (mem_filter.mp hk).2
  have he := h.move hl (abs_nonneg _) hf hg hs₀ hu₀ a e
  have hC : |A⁻¹ (k,a) (l,e)| ≤ 2*(D+2*d*c) := by
    linarith only [he,mul_le_mul_of_nonneg_right hb (abs_nonneg (A⁻¹ (k,a) (l,e))), hD a e]
  exact h.move (fun i j hi hj v w => (hl i j hi hj v w).trans hC)
    ((abs_nonneg _).trans hC) hs hu hs₀ hu₀ x y

end AH.Sweep
