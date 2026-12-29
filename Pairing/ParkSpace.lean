module

public import Pairing.ParkOrder
import Mathlib.Tactic.Linarith

/-! # Capacity and exterior mass bounds from a single empty site -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

theorem seat_card (z : Site n) (h : A ≠ univ) : (seat z A).card = A.card+1 := by
  obtain ⟨x,hx,_,he⟩ := seat_one z h
  rw [he,card_insert_of_notMem hx]

theorem capacity (l : List (Site n)) : (fill l).card ≤ l.length := by
  induction l with
  | nil => simp [fill]
  | cons z l ih =>
    rw [fill,List.length_cons]
    by_cases h : fill l = univ
    · rw [h] at ih ⊢
      exact (card_le_card (subset_univ _)).trans (by omega)
    rw [seat_card z h]
    omega

theorem capacity_eq (h : fill l ≠ univ) : (fill l).card = l.length := by
  induction l with
  | nil => simp [fill]
  | cons z l ih =>
    rw [fill] at h ⊢
    have hn : fill l ≠ univ :=
      fun he => h (eq_univ_of_forall fun x => grow _ _ (he.symm ▸ mem_univ x))
    rw [seat_card z hn,ih hn,List.length_cons]

theorem ext_bound (hx : x ∉ fill l) (hl : ∀ z ∈ l, dist x z ≤ r) :
    fill l ⊆ disk x (2*r) := by
  induction l with
  | nil => simp [fill]
  | cons z l ih =>
    rw [fill] at hx ⊢
    have hx' : x ∉ fill l := fun h => hx (grow z _ h)
    intro y hy
    rcases seat_mem.mp hy with h|h
    · exact ih hx' (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h
    have hz := hl z (List.mem_cons_self ..)
    have ht := closer (h x hx')
    rw [dist_symm z x] at ht
    exact mem_disk.mpr ((dist_tri _ z _).trans (by omega))

theorem outside (hx : x ∉ fill l) (hl : ∀ z ∈ l, dist x z ≤ r) :
    l.length ≤ (4*r+1)^2 := by
  rw [← capacity_eq (fun he => hx (he.symm ▸ mem_univ x))]
  refine (card_le_card (ext_bound hx hl)).trans ?_
  simpa only [← mul_assoc,show 2*2 = (4:ℕ) by decide] using disk_card x (2*r)

end AH.Park
