module

public import Pairing.ClipMove
import Mathlib.Tactic.Abel

/-! # Equality of sectors at a partial observation -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

def shares (R : Finset (Bond n)) (u v : Field n) :=
  (∃ f : Height n, u = v + grad n f) ∧ ∀ e ∈ R, u e = v e

theorem shares.refl (R : Finset (Bond n)) (u : Field n) : shares R u u :=
  ⟨⟨0,by simp⟩,fun _ _ => rfl⟩

theorem shares.symm (h : shares R u v) : shares R v u := by
  obtain ⟨⟨g,rfl⟩,he⟩ := h
  exact ⟨⟨-g,by rw [map_neg]; abel⟩,fun e ha => (he _ ha).symm⟩

theorem shares.trans (h : shares R u v) (k : shares R v p) : shares R u p := by
  obtain ⟨⟨g,rfl⟩,hh⟩ := h
  obtain ⟨⟨f,rfl⟩,he⟩ := k
  exact ⟨⟨f+g,by rw [map_add,add_assoc]⟩,fun e ha => (hh _ ha).trans (he _ ha)⟩

theorem shares.down (h : shares R u v) (hs : S ⊆ R) : shares S u v :=
  ⟨h.1,fun _ he => h.2 _ (hs he)⟩

theorem shares.visible (h : shares R u v) : restrict R u = restrict R v := restrict_eq h.2

theorem shares.pinned (h : shares R u v) :
    ∃ f : Height n, u = v + grad n f ∧ ∀ e ∈ R, grad n f e = 0 := by
  obtain ⟨⟨f,rfl⟩,he⟩ := h
  exact ⟨f,rfl,fun e h' => by simpa only [Pi.add_apply,add_eq_left] using he e h'⟩

theorem shares.rotation (v : Field n) (hg : ∀ e ∈ R, grad n g e = 0) :
    shares R (v+grad n g) v := ⟨⟨_,rfl⟩,fun _ he => by rw [Pi.add_apply,hg _ he,add_zero]⟩

def flux (W : Finset (Turn n)) (u : Field n) := ∑ t ∈ W, signed u t

theorem flux_add (W : Finset (Turn n)) (u v : Field n) :
    flux W (u+v) = flux W u + flux W v := by simp only [flux,signed_add,sum_add_distrib]

theorem flux_sub (W : Finset (Turn n)) (u v : Field n) :
    flux W (u-v) = flux W u - flux W v := by simp only [flux,signed_sub,sum_sub_distrib]

theorem flux_grad (hc : (network n).Circuit W) (g : Height n) : flux W (grad n g) = 0 := by
  simp only [flux,signed_grad,hc.gradient g]

theorem shares.flux_eq (h : shares R u v) (hc : (network n).Circuit W) : flux W u = flux W v := by
  obtain ⟨g,rfl⟩ := h.1
  rw [flux_add,flux_grad hc,add_zero]

end AH.Park
