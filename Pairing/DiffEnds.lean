module

public import Pairing.DiffNet
import Mathlib.Tactic.Linarith

/-! # Endpoint sets, dense connected subsets and a diameter bound -/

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

def ends (S : Finset (Bond n)) : Finset (Site n) := S.biUnion fun e => {tail e,head e}

theorem ends_mem : x ∈ ends S ↔ ∃ e ∈ S, x = tail e ∨ x = head e := by
  simp [ends]

theorem ends_tail (h : e ∈ S) : tail e ∈ ends S := ends_mem.mpr ⟨_,h,.inl rfl⟩
theorem ends_head (h : e ∈ S) : head e ∈ ends S := ends_mem.mpr ⟨_,h,.inr rfl⟩

theorem ends_mono (hs : S ⊆ T) : ends S ⊆ ends T :=
  biUnion_subset_biUnion_of_subset_left _ hs

theorem ends_union (S T : Finset (Bond n)) : ends (S ∪ T) = ends S ∪ ends T :=
  union_biUnion ..

theorem ends_size (S : Finset (Bond n)) : (ends S).card ≤ 2*S.card := by
  apply card_biUnion_le.trans
  have ha (e : Bond n) : ({tail e,head e} : Finset (Site n)).card ≤ 2 :=
    (card_insert_le ..).trans (by simp)
  simpa [mul_comm] using sum_le_sum (s := S) (fun e _ => ha e)

theorem incident_mono (hs : P ⊆ U) : incident P ⊆ incident U :=
  fun _ he => incident_iff.mpr ((incident_iff.mp he).imp (@hs _) (@hs _))

theorem linked.diameter (hp : linked P) (hx : x ∈ P) (hy : y ∈ P) :
    dist x y < P.card := by
  have hr : range (dist x y+1) ⊆ P.image (dist x) := by
    intro k hk
    have hl := mem_range.mp hk
    by_cases he : k = 0
    · exact mem_image.mpr ⟨x,hx,(dist_self _).trans he.symm⟩
    by_contra hn
    have hh (z) (hz : z ∈ P) : dist x z ≠ k := fun h => hn (mem_image.mpr ⟨z,hz,h⟩)
    have hs : stable P (disk x (k-1)) := by
      intro a ha b hb hab
      have e₁ := dist_tri x a b
      have e₂ := dist_tri x b a
      rw [dist_symm b a] at e₂
      rw [mem_disk,mem_disk]
      have := hh a ha
      have := hh b hb
      omega
    have ha := mem_disk.mp ((hp.2 _ hs x hx y hy).mp (by simp))
    omega
  exact (card_range _).symm.le.trans ((card_le_card hr).trans card_image_le)

def rich (K : ℕ) (D P : Finset (Site n)) := linked P ∧ P.card ≤ K*(P ∩ D).card

def cloud (K : ℕ) (D : Finset (Site n)) : Finset (Site n) :=
  univ.filter fun x => ∃ P, rich K D P ∧ x ∈ P

theorem rich.into (h : rich K D P) : P ⊆ cloud K D :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,_,h,hx⟩

theorem cloud_mono (hs : D ⊆ U) : cloud K D ⊆ cloud K U := by
  intro x hx
  obtain ⟨_,P,hp,hx⟩ := mem_filter.mp hx
  exact rich.into ⟨hp.1,hp.2.trans (Nat.mul_le_mul_left K
    (card_le_card (inter_subset_inter_left hs)))⟩ hx

end AH.Park
