module

public import Pairing.RouteLog
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # The allowed interval under a forward shift and its crossed reverse -/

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

def delta (a b : V) := Tie.point a - Tie.point b

def sector (u v : E → V) (N : E → ℕ) (D : V → ℝ) :=
  (Tie.base N).filter (fun t => Tie.div u v t = D)

theorem sector_iff : t ∈ sector u v N D ↔ t ∈ Tie.base N ∧ Tie.div u v t = D :=
  mem_filter

theorem amount_sector (ht : t ∈ sector u v N D) : 0 < amount N t :=
  amount_pos (sector_iff.mp ht).1

theorem Sent.div (h : Sent M A N k t p) : Tie.div u v p = delta a b :=
  h.path.1

theorem div_add (u v : E → V) (t p : E → ℤ) :
    Tie.div u v (t+p) = Tie.div u v t + Tie.div u v p :=
  map_add (Tie.Kit.divergence u v) _ _

theorem div_sub (u v : E → V) (t p : E → ℤ) :
    Tie.div u v (t-p) = Tie.div u v t - Tie.div u v p :=
  map_sub (Tie.Kit.divergence u v) _ _

theorem Sent.forward (h : Sent M A N k t p) (ht : t ∈ sector u v N D) :
    t+p ∈ sector u v N (D+delta a b) := by
  obtain ⟨ht,he⟩ := sector_iff.mp ht
  refine sector_iff.mpr ⟨(Tie.within ..).mpr (fun e => ?_),by rw [div_add,he,h.div]⟩
  have hv := (Tie.within ..).mp ht e
  rw [Pi.add_apply]
  by_cases hp : p e = 0
  · rwa [hp,add_zero]
  have ha := h.middle hp
  rw [centers,mem_Icc] at ha
  have hu := abs_le.mp (h.unit_steps e)
  omega

theorem Sent.backward (h : Sent M A N k t p) (h' : Sent L A N k t' q)
    (ht : t ∈ sector u v N D) (ht' : t' ∈ sector u v N D) (hh : t+p = t'+q) :
    t-q ∈ sector u v N (D-delta a b) := by
  obtain ⟨ht,he⟩ := sector_iff.mp ht
  refine sector_iff.mpr ⟨(Tie.within ..).mpr (fun e => ?_),by rw [div_sub,he,h'.div]⟩
  have hv := (Tie.within ..).mp ht e
  have hv' := (Tie.within ..).mp (sector_iff.mp ht').1 e
  have hh' : t e + p e = t' e + q e := congrFun hh e
  rw [Pi.sub_apply]
  by_cases hp : p e = 0
  · omega
  have ha := h.middle hp
  rw [centers,mem_Icc] at ha
  have hu := abs_le.mp (h'.unit_steps e)
  omega

omit [Fintype E] in
theorem meet (h : Sent M A N k t p) (h' : Sent L A N k t' q) (hh : t+p = t'+q) :
    Cross M L A N k (t-q) p q := by
  have he : t-q+p = t' := by rw [sub_add_eq_add_sub,hh,add_sub_cancel_right]
  exact ⟨by rw [sub_add_cancel]; exact h,by rw [he]; exact h'⟩

end AH.Route
