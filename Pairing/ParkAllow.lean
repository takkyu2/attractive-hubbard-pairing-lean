module

public import Pairing.ParkRoster

/-! # Exact characterization of admissible currents by local solvability -/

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

theorem updated_small (hh : 0 < h) (hm : h ≤ m) (hw : works m h F u) (e : Bond n) :
    |updated m h F u e| ≤ (m:ℤ) := by
  by_cases he : ∃ i ∈ roster h F u, e ∈ taken i
  · obtain ⟨i,hi,he⟩ := he
    rw [updated_inside hw hi he]
    exact (piece_possible hw hi).chosen.fits e he
  rw [updated_outside hw (fun i hi he' => he ⟨i,hi,he'⟩)]
  exact le_trans (le_of_not_gt fun h => he (covers_seed hh hw.1 h)) (Int.ofNat_le.mpr hm)

theorem allowed_iff (hh : 0 < G.h) :
    (model G).allowed G F u ↔ works G.m G.h F u := by
  constructor
  · rintro ⟨v,T,J,hk⟩
    exact accepted hk
  intro hw
  let J := roster G.h F u
  let T := F ∪ (model G).region J
  let v := updated G.m G.h F u
  have hs (e : Bond n) : e ∈ T ↔ e ∈ F ∨ e ∈ (model G).region J := mem_union
  refine ⟨v,T,J,?_⟩
  have hp : (model G).permit G J T (Tie.Kit.offsets v u) ∧ (model G).frozen J T = F := by
    refine Tie.Kit.permit_of (fun _ hi _ hj => roster_distinct hi hj)
      (fun _ hi _ => free_iff hi) hs ?_ ?_ ?_
    · intro i hi
      change accepts G i (Tie.Kit.offsets v u)
      refine ⟨?_,piece_possible hw hi,fun e he => updated_inside hw hi he⟩
      change area G.h (restrict (taken i) u) = zone i
      rw [(roster_mem.mp hi).2]
      exact subarea (roster_mem.mp hi).1 hw.1
    · intro e he
      have hv : v e = u e :=
        updated_outside hw fun _ hi he' => ((free_iff hi).mp he').2 he
      exact Prod.ext (hv.trans (hw.1 e he)) (hw.1 e he)
    intro e he
    have hn : ∀ i ∈ J, e ∉ taken i := fun i hi hi' => he
      ((hs e).mpr (.inr ((model G).region_iff.mpr ⟨i,hi,hi'⟩)))
    refine ⟨updated_outside hw hn,Tie.core_iff.mpr (le_of_not_gt fun h => ?_)⟩
    obtain ⟨i,hi,h'⟩ := covers_seed hh hw.1 (e := e) h
    exact hn i hi h'
  exact ⟨hp.1,hp.2,updated_small hh G.sep hw⟩

end AH.Park
