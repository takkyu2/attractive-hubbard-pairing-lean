module

public import QXY.PatchGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Assign one site to each unit of excess, nearest first with deterministic ties -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

def order (z x : Site n) := dist z x * Fintype.card (Site n) +
  ((Fintype.equivFin (Site n)) x).val

theorem earlier (h : dist z x < dist z y) : order z x < order z y := by
  have ht := Nat.mul_le_mul_right (Fintype.card (Site n)) (show dist z x+1 ≤ dist z y from h)
  rw [Nat.add_mul,one_mul] at ht
  exact lt_of_lt_of_le (Nat.add_lt_add_left (Fin.isLt _) _) (ht.trans (Nat.le_add_right ..))

theorem closer (h : order z x ≤ order z y) : dist z x ≤ dist z y :=
  le_of_not_gt fun he => (earlier he).not_ge h

theorem order_inj (z : Site n) : Injective (order z) := by
  intro x y he
  have hd := le_antisymm (closer he.le) (closer he.ge)
  rw [order,order,hd] at he
  exact (Fintype.equivFin (Site n)).injective (Fin.ext (Nat.add_left_cancel he))

def seat (z : Site n) (A : Finset (Site n)) :=
  A ∪ Aᶜ.filter (fun x => ∀ y ∉ A, order z x ≤ order z y)

@[simp] theorem seat_mem : x ∈ seat z A ↔ x ∈ A ∨ (∀ y ∉ A, order z x ≤ order z y) := by
  rw [seat,mem_union,mem_filter,mem_compl]
  tauto

theorem grow (z : Site n) (A : Finset (Site n)) : A ⊆ seat z A :=
  fun _ h => seat_mem.mpr (.inl h)

theorem seat_mono (z : Site n) (h : A ⊆ B) : seat z A ⊆ seat z B := by
  intro x hx
  exact seat_mem.mpr ((seat_mem.mp hx).imp (fun hh => h hh) fun hh y hy => hh y (fun h' => hy (h h')))

theorem seat_one (z : Site n) (h : A ≠ univ) :
    ∃ x ∉ A, (∀ y ∉ A, order z x ≤ order z y) ∧ seat z A = insert x A := by
  obtain ⟨y,hy⟩ : ∃ y, y ∉ A := by
    by_contra! h'
    exact h (eq_univ_of_forall h')
  obtain ⟨x,hx,he⟩ := exists_min_image Aᶜ (order z) ⟨y,mem_compl.mpr hy⟩
  have hm : ∀ y ∉ A, order z x ≤ order z y := fun _ h' => he _ (mem_compl.mpr h')
  refine ⟨x,mem_compl.mp hx,hm,?_⟩
  ext b
  rw [seat_mem,mem_insert]
  constructor
  · rintro (hb|hb)
    · exact .inr hb
    by_cases hh : b ∈ A
    · exact .inr hh
    exact .inl (order_inj z (le_antisymm (hb x (mem_compl.mp hx)) (hm b hh)))
  rintro (rfl|hb)
  · exact .inr hm
  exact .inl hb

def fill : List (Site n) → Finset (Site n)
  | [] => ∅
  | z :: l => seat z (fill l)

theorem fill_mono (h : l.Sublist l') : fill l ⊆ fill l' := by
  induction h with
  | slnil => exact Subset.rfl
  | cons a _ ih => exact ih.trans (grow ..)
  | cons_cons a _ ih => exact seat_mono a ih

end AH.Park
