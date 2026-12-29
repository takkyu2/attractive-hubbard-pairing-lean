module

public import Pairing.RoutePost
import Mathlib.Tactic.Abel

/-! # Reconstruction of the two input currents from their crossed image -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Route
open QXY.Ray

variable {V E : Type} [Fintype E] {u v : E → V} {a b x y : V} {S T R : Finset E}
  {e : E} {p q t t' : E → ℤ} {N : E → ℕ} {D : V → ℝ}

open QXY QXY.Dipole Detour
variable {n : ℕ}

open Tie (Window centers coeff)
variable {A W : Finset E} {k : ℕ} {δ : ℝ} {M L : Map n u v a b}

variable {z w : E → ℤ}

abbrev Duo (E : Type) := (E → ℤ) × (E → ℤ)
variable {j j' : Duo E} {w' : E → ℤ}

local notation "℘" => mail M A N k
local notation "ℚ₀" => mail L A N k

def returnTo (L : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ) (j : Duo E) :=
  j.1 - mail L A N k j.2

def flags (M L : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ) (j : Duo E) :=
  Cross.record M L A N k (returnTo L A N k j) (mail M A N k j.1) (mail L A N k j.2)

structure Twin (M L : Map n u v a b) (A : Finset E) (N : E → ℕ) (k : ℕ) (D : V → ℝ)
    (w : E → ℤ) (j : Duo E) : Prop where
  left : j.1 ∈ sector u v N D
  right : j.2 ∈ sector u v N D
  send₁ : Sent M A N k j.1 (mail M A N k j.1)
  send₂ : Sent L A N k j.2 (mail L A N k j.2)
  dest₁ : j.1 + mail M A N k j.1 = w
  dest₂ : j.2 + mail L A N k j.2 = w

theorem twin (hm : covers M A) (hl : covers L A)
    (hj : j ∈ booked M L A N k D w) : Twin M L A N k D w j := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hj
  obtain ⟨h₁,e₁⟩ := byPost_iff.mp h₁
  obtain ⟨h₂,e₂⟩ := byPost_iff.mp h₂
  exact ⟨(issued_iff.mp h₁).1,(issued_iff.mp h₂).1,delivered hm h₁,delivered hl h₂,e₁,e₂⟩

namespace Twin

variable (h : Twin M L A N k D w j)
include h

local notation "σ" => returnTo L A N k

theorem backward : σ j ∈ sector u v N (D-delta a b) :=
  h.send₁.backward h.send₂ h.left h.right (h.dest₁.trans h.dest₂.symm)

theorem cross : Cross M L A N k (σ j) (℘ j.1) (ℚ₀ j.2) :=
  meet h.send₁ h.send₂ (h.dest₁.trans h.dest₂.symm)

omit [Fintype E] h in
theorem first : σ j + ℚ₀ j.2 = j.1 := sub_add_cancel ..

theorem second : σ j + ℘ j.1 = j.2 := by
  rw [returnTo,sub_add_eq_add_sub,h.dest₁,← h.dest₂,add_sub_cancel_right]

theorem unique (h' : Twin M L A N k D w' j') (hz : σ j = σ j')
    (hf : flags M L A N k j = flags M L A N k j') : w = w' ∧ j = j' := by
  have hh := h.cross
  unfold flags at hf
  rw [hz] at hh hf
  obtain ⟨hp,hq⟩ := hh.unique h'.cross hf
  have h₁ := first (L := L) (A := A) (N := N) (k := k) (j := j)
  have h₂ := h.second
  rw [hz,hq,first] at h₁
  rw [hz,hp,h'.second] at h₂
  exact ⟨by rw [← h.dest₁,hp,← h₁,h'.dest₁],Prod.ext h₁.symm h₂.symm⟩

end Twin
end AH.Route
