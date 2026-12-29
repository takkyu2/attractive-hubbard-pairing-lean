module

public import Pairing.AdjacentMinor
public import Pairing.AnyTick
public import Pairing.StageEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The free column needed to move an opening to the preceding idle row -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep
open GibbsTrace Wick Records Wire Wick.Clock Matrix

variable {X : Type} [Fintype X] {n : ℕ} {r s : Fin (n+1)}

theorem silent_row (P : Fin (n+1) → Row X) (z : X) (hr : P r = waitAt z) (x : X)
    (k : Grid n X) : sparse P (r,x) k = Wick.Clock.free n X (r,x) k := by
  rw [sparse,Wick.Clock.row]
  simp [hr,waitAt]

theorem silent_column (P : Fin (n+1) → Row X) (z y : X)
    (hr : P r = waitAt z) (h : r.val+1 = s.val)
    (hc : ∀ u, sparse P (s,u) (s,y) = if u = y then 1 else 0) (k : Grid n X) :
    sparse P k (s,y) = (if k = (s,y) then 1 else 0) - (if k = (r,y) then 1 else 0) := by
  have hh : s ≠ r := by intro he; subst s; omega
  obtain ⟨j,u⟩ := k
  by_cases he : j = s
  · subst j
    simp [hc,hh]
  rw [← free_after h y (j,u)]
  by_cases hf : j = r
  · subst j
    exact silent_row _ _ hr _ _
  rw [sparse,Wick.Clock.row,free_after h y (j,u)]
  simp [he,hf]

theorem before_minor (P : Fin (n+1) → Row X) (z x y : X)
    (hr : P r = waitAt z) (h : r.val+1 = s.val)
    (hc : ∀ u, sparse P (s,u) (s,y) = if u = y then 1 else 0) :
    (sparse P).adjugate (s,x) (s,y) = (sparse P).adjugate (r,x) (r,y) :=
  adjugate_slide _ x y (by intro he; subst s; omega)
    (fun k => (silent_row P z hr x k).trans (free_before h x k))
    (silent_column P z y hr h hc)

theorem unit_column (P : Fin (n+1) → Row X) (y : X) (h : r.val+1 = s.val)
    (hc : ((P s).a = 1 ∧ (P s).x ≠ y) ∨ ∃ z, P s = jump z z)
    (u : X) : sparse P (s,u) (s,y) = if u = y then 1 else 0 := by
  have hh : s ≠ r := by intro he; subst s; omega
  rw [sparse,Wick.Clock.row,free_after h y (s,u)]
  rcases hc with ⟨ha,hx⟩|⟨z,hj⟩
  · simp [hh,ha,hx]
  by_cases he : z = u
  · subst u
    simp [hh,hj,jump]
  simp [hh,hj,jump,he]

end AH.Sweep
