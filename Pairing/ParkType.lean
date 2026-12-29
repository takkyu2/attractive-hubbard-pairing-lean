module

public import Pairing.ParkFix
public import Pairing.TieSector

/-! # Using a correction region and its free incident edges as a finite type -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

open Tie (Off Kit Dial)
variable {G : Dial (Bond n)}

abbrev Piece (n : ℕ) :=
  {i : Finset (Site n) × Finset (Bond n) //
    linked i.1 ∧ i.2.Nonempty ∧ i.2 ⊆ incident i.1}

def zone (i : Piece n) := i.val.1
def taken (i : Piece n) := i.val.2
def size (i : Piece n) := (zone i).card

def second (x : Bond n → Off) (e : Bond n) := (x e).2

variable {J : Finset (Piece n)} {i j : Piece n} {p : Bond n → Off}

def accepts (G : Dial (Bond n)) (i : Piece n) (p : Bond n → Off) :=
  area G.h (restrict (taken i) (second p)) = zone i ∧
  possible (zone i) (taken i) G.m (second p) ∧
  ∀ e ∈ taken i, (p e).1 = (p e).2 + grad n (fix (zone i) (taken i) G.m (second p)) e

theorem linked_zone (i : Piece n) : linked (zone i) := i.property.1
theorem incident_sub (i : Piece n) : taken i ⊆ incident (zone i) := i.property.2.2

theorem accepts_congr {p' : Bond n → Off} (h : ∀ e ∈ taken i, p e = p' e) :
    accepts G i p ↔ accepts G i p' := by
  have hh : ∀ e ∈ taken i, second p e = second p' e :=
    fun e he => congrArg Prod.snd (h e he)
  rw [accepts,accepts,restrict_eq hh,possible_congr hh,fix_congr hh]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun e => forall_congr' fun he => by rw [h e he]

def model (G : Dial (Bond n)) : Kit (Piece n) (Bond n) where
  ready i := incident (zone i)
  used := taken
  apart i j := aside (zone i) (zone j)
  takes := accepts G
  consumes i := i.property.2.1
  inside := incident_sub
  sym _ _ h := h.symm
  separate _ j h := Disjoint.mono_right (incident_sub j) h.edges
  reads _ _ _ h := accepts_congr h

theorem accepts.delta (ha : accepts G i p) :
    Tie.Kit.delta (taken i) p = grad n (fix (zone i) (taken i) G.m (second p)) := by
  funext e
  by_cases he : e ∈ taken i
  · rw [Tie.Kit.delta,ite_eq_left he,ha.2.2 e he,add_sub_cancel_left]
  rw [Tie.Kit.delta,ite_eq_right he,ha.2.1.chosen.outside e he]

theorem accepts.mass (ha : accepts G i p) :
    (G.h:ℝ)^2 * size i ≤ Tie.Kit.square (taken i) p := by
  have he := energy_bill (taken i) G.h (second p)
  rw [ha.1] at he
  exact he

theorem accepts.roots (ha : accepts G i p)
    (he : e ∈ taken i) (hp : 0 < weight G.h (second p) e) : tail e ∈ zone i := by
  rw [← ha.1,area]
  exact origin (by rwa [weight_restrict,ite_eq_left he])

end AH.Park
