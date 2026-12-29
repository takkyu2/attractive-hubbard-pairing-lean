module

public import Pairing.RouteChoice

/-! # Extracting a simple integral path on the lifted graph -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Route
open QXY.Ray

variable {V E : Type} [Fintype E] {u v : E → V} {a b x y : V} {S T R : Finset E}
  {e : E} {p q t t' : E → ℤ} {N : E → ℕ} {D : V → ℝ}

def support (p : E → ℤ) := univ.filter fun e => p e ≠ 0

@[simp] theorem on_path : e ∈ support p ↔ p e ≠ 0 := by simp [support]

def Path (u v : E → V) (a b : V) (S : Finset E) (p : E → ℤ) :=
  Tie.div u v p = Tie.point a - Tie.point b ∧ (∀ e, |p e| ≤ 1) ∧ support p ⊆ S

def take (u v : E → V) (a b : V) (S : Finset E) :=
  if h : Joins u v S a b then current (h.trail.choose) else 0

theorem Joins.take_path (h : Joins u v S a b) : Path u v a b S (take u v a b S) := by
  rw [take,dite_eq_left h]
  exact ⟨div_current h.trail.choose_spec,unit _,fun _ he =>
    uses h.trail.choose_spec (on_path.mp he)⟩

open QXY QXY.Dipole
variable {n : ℕ}

structure Lift (n : ℕ) (u v : E → V) where
  loc : Site n → V
  wire : Bond n → E
  start : ∀ e, u (wire e) = loc e.1
  finish : ∀ e, v (wire e) = loc (tip e)

namespace Lift
variable (L : Lift n u v)

def edges (W : Finset (Bond n)) : Finset E := W.image L.wire

omit [Fintype E] in
@[simp] theorem mem_edges {W : Finset (Bond n)} :
    e ∈ L.edges W ↔ ∃ f ∈ W, L.wire f = e := mem_image

omit [Fintype E] in
theorem joins {W : Finset (Bond n)} {r s : Site n} (h : Detour.Joins W r s) :
    Joins u v (L.edges W) (L.loc r) (L.loc s) := by
  intro f hf
  refine h (fun x => f (L.loc x)) ?_
  intro e he
  simpa only [L.start,L.finish] using hf (L.wire e) (mem_image_of_mem L.wire he)

end Lift
end AH.Route
