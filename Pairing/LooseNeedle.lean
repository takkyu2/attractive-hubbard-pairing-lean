module

public import Pairing.LooseDecay
public import Pairing.HullSetup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A long prescribed link contributes at most the reciprocal source strength -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)

open Wick.Clock.ArrayCore Census.Group
variable {σ τ : Type} [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
  {S : Finset (Label m X)} {T' : Record X (side n)}
  {A : σ → Clock.Placed (Depth (side n) (width X I)) X} {A' : τ → Clock.Placed (Depth (side n) (width X I)) X}

variable {W : SqR (Point X I (side n))}

variable {d : Label m X → Label m X → ℕ} {B : Finset (Label m X)}
  {p : Bool → Label m X} {ν : ℝ} {D h : ℕ}
open Census

open Wick.Clock

theorem needle_last {p q : ℕ} {i : Fin (p+1)} {j : Fin (q+1)} {s : ℝ}
    (hs : 0 < s) (a : Fin (q+1)) :
    (unitMove (needle i j s))⁻¹ (Sum.inr a) (Sum.inr (Fin.last q)) = 1/s := by
  rw [move_inv _ (by rw [needle_overlap]; exact hs.ne'),corner,Matrix.one_apply_eq]
  simp only [resol,fromBlocks_apply₂₂,past,Matrix.of_apply,Fin.le_last,ite_true,needle_overlap]
  field_simp
  ring

omit [AddCommGroup X] in
theorem span_left (x : Strip X I (side n)) : onSpan x x.left := ⟨rfl,le_rfl,x.lt.le⟩

theorem needle_local {x y : Strip X I (side n)} {i : x.Idx} {j : y.Idx} {s : ℝ}
    (hs : 0 < s) (h : (Placed.move x y).valid (finePins I T))
    (hl : (foot I T (.move x y)).card ≤ 4*L) :
    ∀ a c : Span.JoinedIdx x y,
      close δ T L (x.column y a) (x.paired y c) ∨
        |(unitMove (needle i j s))⁻¹ a c| ≤ 1/s := by
  rw [move_foot] at hl
  have hx := (track_le T x false).le.trans ((card_le_card subset_union_left).trans hl)
  have hy := (track_le T y true).le.trans ((card_le_card subset_union_right).trans hl)
  rintro a (c|c)
  · cases a with
    | inl a => exact .inl (near_quiet h.1 hx (on_pos x a) (on_pos x c))
    | inr a =>
      have hp : 0 < Clock.overlap (needle i j s) := by rwa [needle_overlap]
      right
      rw [arm _ hp,needle_overlap,abs_of_pos (by positivity)]
  refine Fin.lastCases ?_ (fun c => ?_) c
  · rw [Span.paired,Sum.elim_inr,ite_eq_left rfl]
    cases a with
    | inl a => exact .inl (near_quiet h.1 hx (on_pos x a) (span_left x))
    | inr a =>
      right
      rw [needle_last hs,abs_of_pos (by positivity)]
  rw [Span.paired,Sum.elim_inr,ite_eq_right (Fin.castSucc_ne_last c)]
  cases a with
  | inl a =>
    right
    rw [needle_back i j s hs,abs_zero]
    positivity
  | inr a => exact .inl (near_quiet h.2.1 hy (on_pos y a) (on_pos y c.castSucc))

end AH.Sweep.Beacon
