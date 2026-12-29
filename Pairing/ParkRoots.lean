module

public import Pairing.ParkJoin
public import Pairing.ParkLoad
public import Pairing.ParkEdge
import Mathlib.Tactic.Linarith

/-! # The sites charged by a large input and the occupied volume of each component -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

theorem zero_dist (h : dist z x = 0) : z = x := by
  by_contra hn
  obtain ⟨y,hy,_⟩ := approach hn
  omega

theorem requester (z : Site n) (A : Finset (Site n)) : z ∈ seat z A := by
  by_cases hh : z ∈ A
  · exact grow z A hh
  refine seat_mem.mpr (.inr fun x _ => ?_)
  by_cases he : z = x
  · rw [he]
  exact (earlier (by simpa using Nat.pos_of_ne_zero (mt zero_dist he) :
    dist z z < dist z x)).le

theorem roots (h : z ∈ l) : z ∈ fill l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [fill]
    rcases List.mem_cons.mp h with hx|hx
    · subst x; exact requester ..
    exact grow _ _ (ih hx)

theorem origin {w : Bond n → ℕ} (h : 0 < w e) : tail e ∈ patch w :=
  roots (request_mem.mpr ⟨e,h,rfl⟩)

theorem seed (hh : 0 < h) (he : (h:ℤ) < |u e|) : tail e ∈ area h u :=
  origin (w := weight h u) ((load_pos hh (u e)).mpr he)

theorem monotone (h : ℕ) (u : Bond n → ℤ) (hs : S ⊆ T) :
    area h (restrict S u) ⊆ area h (restrict T u) := by
  refine patch_mono fun e => ?_
  rw [weight_restrict,weight_restrict]
  by_cases he : e ∈ S
  · simp [he,hs he]
  simp [he]

theorem cut_weight {w : Bond n → ℕ} (hp : Island (patch w) P) :
    patch (part w P) = P := (part_eq hp.closed).trans (inter_eq_right.mpr hp.inside)

theorem cost_unit (hp : Island (area h u) P) (hne : P ≠ univ) :
    ∑ e, part (weight h u) P e = P.card := by
  have he := cut_weight (w := weight h u) hp
  exact (patch_exact (he.symm ▸ hne : patch (part (weight h u) P) ≠ univ)).symm.trans
    (congrArg Finset.card he)

end AH.Park
