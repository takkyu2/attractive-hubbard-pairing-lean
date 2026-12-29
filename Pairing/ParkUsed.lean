module

public import Pairing.ParkType
public import Pairing.TieRegion
import Mathlib.Tactic.Abel

/-! # Every accepted family consumes exactly the free edges of its components -/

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

variable {J : Finset (Piece n)} {i j : Piece n} {p : Bond n → Off}

variable (hk : (model G).keep G F u v T J)
include hk

theorem selected (hi : i ∈ J) : accepts G i (Tie.Kit.offsets v u) :=
  hk.1.2.1 i hi

theorem separates (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) : aside (zone i) (zone j) :=
  hk.1.1.1 i hi j hj hne

theorem used_eq (hi : i ∈ J) : taken i = incident (zone i) \ F := by
  ext e
  rw [mem_sdiff]
  exact hk.used_iff hi

theorem off_region (he : e ∉ (model G).region J) : weight G.h u e = 0 := by
  by_cases ht : e ∈ T
  · have hf : e ∈ F := (hk.total_iff.mp ht).resolve_right he
    rw [weight,(hk.fixed hf).2,loads_zero]
  have hs := hk.core ht
  rw [abs_int] at hs
  exact ite_eq_right (by omega : ¬G.h < (u e).natAbs)

theorem counted :
    weight G.h u = ∑ i ∈ J, weight G.h (restrict (taken i) u) := by
  funext e
  rw [Finset.sum_apply]
  by_cases he : e ∈ (model G).region J
  · obtain ⟨i,hi,he⟩ := (model G).region_iff.mp he
    change e ∈ taken i at he
    rw [sum_eq_single_of_mem i hi,weight_restrict,ite_eq_left he]
    intro j hj hne
    rw [weight_restrict,ite_eq_right]
    exact disjoint_left.mp ((model G).clear hk.1.1 i hi j hj (Ne.symm hne)) he
  rw [off_region hk he]
  exact (sum_eq_zero fun i hi => by
    rw [weight_restrict,ite_eq_right]
    exact fun h => he ((model G).region_iff.mpr ⟨i,hi,h⟩)).symm

theorem occupied : area G.h u = J.biUnion zone := by
  have ha (i : Piece n) (hi : i ∈ J) :
      patch (weight G.h (restrict (taken i) u)) = zone i := (selected hk hi).1
  rw [area,counted hk,patch_total]
  · exact biUnion_congr rfl ha
  intro i hi j hj hne
  rw [ha i hi,ha j hj]
  exact (separates hk hi hj hne).disj

theorem selected_island (hi : i ∈ J) : Island (area G.h u) (zone i) := by
  rw [occupied hk]
  exact join_island (fun j _ => linked_zone j) (fun _ hj _ hl => separates hk hj hl) i hi

end AH.Park
