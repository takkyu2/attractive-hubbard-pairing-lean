module

public import Pairing.ScanMass
import Mathlib.Tactic.Linarith

/-! # The complete observation lies inside four fixed density enlargements -/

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

def envelope (D : Finset (Site n)) := cloud 5 (spread D)

theorem read_in (hw : works m h F u) (hh : 0 < h) :
    ends (readSet m h F u) ⊆ envelope (raw h F u) := by
  intro z hz
  let R := readSet m h F u
  let D := guardSet h F u
  have ha : z ∈ D ∪ ends R := mem_union_right _ hz
  let P := component (D ∪ ends R) z
  have hp : Island (D ∪ ends R) P := island ha
  refine rich.into (P := P) ⟨hp.chain,?_⟩ (self_mem ha)
  change P.card ≤ 5*(P ∩ D).card
  by_cases hu : area h u = univ
  · have hs : P ⊆ D := (subset_univ P).trans (hu ▸ guard_area h F u)
    rw [inter_eq_left.mpr hs]
    omega
  have hc : visitedCount D P R ≤
      (P ∩ D).card + 4*∑ e ∈ R, part (weight h u) P e :=
    scan_cost hw hh (hp.closed.down subset_union_right)
  rw [visitedCount,inter_eq_left.mpr hp.inside] at hc
  have he : ∑ e ∈ R, part (weight h u) P e ≤ (P ∩ D).card :=
    (sum_le_sum_of_subset (subset_univ R)).trans
      (part_cost (hp.closed.down ((guard_area h F u).trans subset_union_left)) hu F)
  omega

theorem envelope_mono (hs : P ⊆ Q) : envelope P ⊆ envelope Q :=
  cloud_mono (cloud_mono (cloud_mono (cloud_mono hs)))

end AH.Park
