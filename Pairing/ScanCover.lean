module

public import Pairing.MistReach
public import Pairing.ParkUnique

/-! # The entire initial marked set is paid for by the defect bonds -/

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

theorem raw_subset (hk : (model G).keep G F u v T J) : raw G.h F u ⊆ ends T := by
  apply union_subset (ends_mono (fun _ he => hk.total_iff.mpr (.inl he)))
  rw [occupied hk]
  intro x hx
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hx
  have he : (x,false) ∈ incident (zone i) := incident_iff.mpr (.inl (by simpa using ha))
  simpa using ends_tail (hk.1.1.2 i hi he)

def buffer (T : Finset (Bond n)) := cloud 6 (envelope (ends T))

theorem mask_subset (hk : (model G).keep G F u v T J) (hh : 0 < G.h) :
    mask (readSet G.m G.h F u) ⊆ buffer T :=
  cloud_mono ((read_in (accepted hk) hh).trans (envelope_mono (raw_subset hk)))

end AH.Park
