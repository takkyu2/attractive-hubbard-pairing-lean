module

public import Pairing.ParkField
public import Pairing.ParkView
import Mathlib.Tactic.Abel

/-! # Local integer heights, zero boundary data and the upper capacity constraint -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

abbrev Height (n : ℕ) := Site n → ℤ
abbrev Field (n : ℕ) := Bond n → ℤ

def grad (n : ℕ) : Height n →+ Field n where
  toFun g e := g (tail e) - g (head e)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp; abel

@[simp] theorem grad_at (g : Height n) (e : Bond n) :
    grad n g e = g (tail e) - g (head e) := rfl

structure Repair (P : Finset (Site n)) (S : Finset (Bond n)) (m : ℕ)
    (u : Field n) (g : Height n) : Prop where
  border : ∀ z ∉ P, g z = 0
  outside : ∀ e ∉ S, grad n g e = 0
  fits : ∀ e ∈ S, |u e + grad n g e| ≤ (m:ℤ)

def possible (P : Finset (Site n)) (S : Finset (Bond n)) (m : ℕ) (u : Field n) :=
  ∃ g, Repair P S m (restrict S u) g

def fix (P : Finset (Site n)) (S : Finset (Bond n)) (m : ℕ) (u : Field n) :=
  if h : possible P S m u then Classical.choose h else 0

def works (m h : ℕ) (F : Finset (Bond n)) (u : Field n) :=
  (∀ e ∈ F, u e = 0) ∧
    ∀ P, Island (area h u) P → possible P (incident P \ F) m u

variable {g : Height n}

theorem possible_iff : possible P S m u ↔ ∃ g, Repair P S m u g := by
  unfold possible
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,h.border,h.outside,fun e he => by simpa only [restrict,ite_eq_left he] using h.fits e he⟩
  rintro ⟨a,h⟩
  exact ⟨a,h.border,h.outside,fun e he => by simpa only [restrict,ite_eq_left he] using h.fits e he⟩

theorem possible.chosen (hp : possible P S m u) : Repair P S m u (fix P S m u) := by
  rw [fix,dite_eq_left hp]
  have hr := Classical.choose_spec hp
  exact ⟨hr.border,hr.outside,fun e he => by simpa only [restrict,ite_eq_left he] using hr.fits e he⟩

theorem restrict_eq (h : ∀ e ∈ S, u e = v e) : restrict S u = restrict S v := by
  ext e
  rw [restrict,restrict]
  split
  · exact h _ ‹_›
  rfl

theorem possible_congr (h : ∀ e ∈ S, u e = v e) :
    possible P S m u ↔ possible P S m v := by
  rw [possible,possible,restrict_eq h]

theorem fix_congr (h : ∀ e ∈ S, u e = v e) : fix P S m u = fix P S m v := by
  unfold fix possible
  rw [restrict_eq h]

theorem border_zero (hg : ∀ z ∉ P, g z = 0) (he : e ∉ incident P) :
    grad n g e = 0 := by
  rw [incident_iff,not_or] at he
  rw [grad_at,hg _ he.1,hg _ he.2,sub_self]

end AH.Park
