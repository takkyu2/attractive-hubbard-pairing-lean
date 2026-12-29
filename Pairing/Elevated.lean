module

public import Pairing.Cushion
import Mathlib.Tactic.Positivity

/-! # A primary link with both ends in the mask need not be short -/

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
open Wick.Patch GibbsTrace Census.Group

variable {L k : ℕ} {χ : Node X I N → ℝ}
local notation "r₁" => origin Λ A
local notation "c₁" => position Λ A
local notation "Y" => dilate t U


variable {H : SqR (Node X I N)} {m : Node X I N → ℕ}
  {ρ : ℝ} {ι : Type} {r c : ι → Node X I N}

def masked {α : Type} (χ : α → ℝ) (B C : SqR α) :=
  ∀ u v, C u v ≠ B u v → χ u = 0 ∧ χ v = 0

variable (g : Cushion δ T r c L k χ m)
include g

theorem Cushion.high {s : Strip X I N} {p q : Bool} (hs : s.BoundedBy ℛ p q)
    (hb : (track T s).card ≤ 4*L) (u : Node X I N) (hu : onSpan s u)
    (v : Node X I N) (hv : onSpan s v) (hz : χ v = 0) : k+1 ≤ m u+1 :=
  (g.top v hz).symm.le.trans (g.lip v u (near_quiet hs hb hv hu))

theorem Cushion.port (he : masked χ Λ H) {z : Placed (Depth N (width X I)) X}
    (hz : z.valid ℛ) (hr : Piece.regular ρ (z.tile H))
    (hl : (foot I T z).card ≤ 4*L) (i j : (z.tile Λ).Port) :
    m (z.target Λ i) ≤ m (z.source Λ j) + 1 := by
  by_cases hh : z.tile Λ = z.tile H
  · exact g.lip _ _ (near_tile hz (hh.symm ▸ hr) hl i j)
  apply (g.ceiling _).trans
  have hv := (Placed.owns_iff Λ z _).mpr ⟨j,rfl⟩
  cases z with
  | quiet s p => exact (hh rfl).elim
  | move s d =>
    have ht : ∃ u v, H (s.pos u) (d.pos v) ≠ Λ (s.pos u) (d.pos v) := by
      by_contra! hn
      have hx : H.submatrix s.pos d.pos = (Λ).submatrix s.pos d.pos := Matrix.ext hn
      exact hh (congrArg Piece.move hx.symm)
    obtain ⟨u,v,h₁⟩ := ht
    have hf := he _ _ h₁
    rw [move_foot] at hl
    rcases hv with hv|hv
    · exact g.high hz.1 ((track_le T s false).le.trans ((card_le_card subset_union_left).trans hl))
        _ (on_owns hv) _ (on_pos _ u) hf.1
    exact g.high hz.2.1 ((track_le T d true).le.trans ((card_le_card subset_union_right).trans hl))
      _ (on_owns hv) _ (on_pos _ v) hf.2

theorem Cushion.weight (he : masked χ Λ H) (hh : Tiled ℛ Λ A)
    (hl : ∀ z, (foot I T (A z)).card ≤ 4*L)
    (hr : ∀ z, Piece.regular ρ (pieces H A z)) {b : ℝ} (hb : 1 ≤ b) :
    Moderate δ T t U μ β A (fun u => b ^ m u) b := by
  refine ⟨fun _ => by positivity,fun z i j => ?_,fun u v hv => ?_⟩
  · rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ hb (g.port he (hh.valid z) (hr z) (hl z) i j)
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ hb (g.lip u v (near_pulse hv))

end AH.Sweep.Panel
