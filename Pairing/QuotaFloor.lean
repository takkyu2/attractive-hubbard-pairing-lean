module

public import Pairing.QuotaMarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cubic correlation from an unrestricted closed sample and a single reverse tail bound -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Quotas
open Function QXY.Ray


variable {C E J Ω : Type} [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {j : J} {s : Option Bool} {Z : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → E → ℤ}

open Cubic
variable {n k K : ℕ} {q : ℝ} {I : Type} [Fintype I] [Fintype Ω]
  {a b : Cell n} {loc : I → Cell n} {cost : I → ℕ}
  {A : J → Prop} {free : J → Finset (Link n)} {marks : Ω → Finset I}

variable {P : Book Link.src Link.dst (pins3 a b) J} {t : Ω → Link n → ℤ}

variable {M η : ℝ}
local notation "𝓜" => mix P A μ idx free marks

theorem floor (h : P.Observed μ idx t Z) (hz : 0 < Z)
    (hc : Scale q k) (hl : Labels loc cost K)
    (hr : ∀ o, safeEdges Link.src Link.dst loc cost (marks o) (free (idx o)))
    (hg : Grants μ marks 1 (outsidePrice K (q^2) cost))
    (ha : μ (fun o => bit (¬A (idx o))) ≤ 1/4)
    (hs : bought P A free none k q Z)
    (hm : P.made A false ≤ Z → bought P A free (some false) (k+1) q Z) :
    Z ≤ 2178 * (P.made A true + P.made A false) := by
  have ht := P.made_nn A true
  have hf := P.made_nn A false
  by_cases he : P.made A false ≤ Z
  swap
  · linarith
  have hz' : 1/2 ≤ ((𝓜).base Link.src Link.dst).total := by
    rw [closed_eq,norm]
    exact h.retained hz he ha
  have hp : Z * ((𝓜).plus Link.src Link.dst a b).total ≤ P.made A true := by
    rw [plus_eq,norm]
    simpa only [one_mul,Book.size,Book.made] using
      h.redraw (A := A) (some true) (fun _ _ => 1) (fun _ _ => zero_le_one)
  have h₀ := paid (M := 2*((𝓜).base Link.src Link.dst).total) h hz (by linarith)
    (fun j => (mul_comm ..).trans_le ((P.rate_base A j).trans (bit_le _))) zero_le_one
    (by linarith) hg hs hc.pos.1
  have h₁ := paid (M := 16*((𝓜).base Link.src Link.dst).total) h hz (by linarith)
    (fun j => P.rate_reverse A j) (by norm_num) (by linarith) hg (hm he) hc.pos.1
  have h₂ : Tie.change (pins3 a b) (some false) = Route.delta a b := by rw [Tie.shift]; rfl
  simp only [Book.due_base] at h₀
  simp only [Book.due,h₂] at h₁
  have hf' := hc.opening (S := 𝓜) (a := a) (b := b) (A₁ := 16) hl hr h₀ h₁ (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_left (hz'.trans hf') hz.le
  linarith

end AH.Quotas
