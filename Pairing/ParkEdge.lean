module

public import Pairing.ParkIsland
import Mathlib.Tactic.Abel

/-! # Incident bonds of a component of the nearest-site allocation -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

def aside (P Q : Finset (Site n)) := ∀ x ∈ P, ∀ y ∈ Q, 1 < dist x y

theorem aside.symm (h : aside P Q) : aside Q P :=
  fun y hy x hx => (h x hx y hy).trans_eq (dist_symm x y)

theorem aside.disj (h : aside P Q) : Disjoint P Q :=
  disjoint_left.mpr fun x hx hy => by simpa using h x hx x hy

theorem Island.apart (hp : Island U P) (hq : Island U Q) (hn : P ≠ Q) : aside P Q := by
  intro x hx y hy
  exact lt_of_not_ge fun h => hn (hp.eq hq hx
    ((hq.closed x (hp.inside hx) y (hq.inside hy) h).mpr hy))

def incident (P : Finset (Site n)) := univ.filter fun e : Bond n => tail e ∈ P ∨ head e ∈ P

@[simp] theorem incident_iff : e ∈ incident P ↔ tail e ∈ P ∨ head e ∈ P := by
  rw [incident,mem_filter,and_iff_right (mem_univ _)]

theorem unit (e : Bond n) : dist (tail e) (head e) ≤ 1 :=
  (dist_le (x := tail e) (y := head e) (u := left e) (v := right e) rfl rfl).trans
    (dual_ends e).1

theorem aside.edges (h : aside P Q) : Disjoint (incident P) (incident Q) := by
  refine disjoint_left.mpr fun e hp hq => ?_
  rcases incident_iff.mp hp with ht | ht <;> rcases incident_iff.mp hq with hh | hh
  · exact disjoint_left.mp h.disj ht hh
  · exact (h _ ht _ hh).not_ge (unit e)
  · exact (h.symm _ hh _ ht).not_ge (unit e)
  exact disjoint_left.mp h.disj ht hh

def fan (x : Site n) : Finset (Bond n) :=
  {(x,false),(x,true),(x+step false,true),(x+step true,false)}

theorem fan_le (x : Site n) : (fan x).card ≤ 4 := by
  unfold fan
  exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
    (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) 1)) 1)

theorem incident_fan (he : e ∈ incident P) : e ∈ P.biUnion fan := by
  rcases e with ⟨x,i⟩
  cases i
  · rcases incident_iff.mp he with h|h
    · exact mem_biUnion.mpr ⟨x,by simpa using h,by simp [fan]⟩
    exact mem_biUnion.mpr ⟨x-step true,by simpa using h,by simp [fan]⟩
  rcases incident_iff.mp he with h|h
  · exact mem_biUnion.mpr ⟨x-step false,by simpa using h,by simp [fan]⟩
  exact mem_biUnion.mpr ⟨x,by simpa using h,by simp [fan]⟩

theorem incident_size (P : Finset (Site n)) : (incident P).card ≤ 4*P.card := by
  apply (card_le_card (show incident P ⊆ P.biUnion fan from fun _ h => incident_fan h)).trans
  apply card_biUnion_le.trans
  simpa [mul_comm] using sum_le_sum (s := P) (fun x _ => fan_le x)

end AH.Park
