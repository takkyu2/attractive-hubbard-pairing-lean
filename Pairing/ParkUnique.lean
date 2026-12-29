module

public import Pairing.ParkUsed
import Mathlib.Tactic.Abel

/-! # Uniqueness of the corrected currents and all latent component labels -/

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

theorem piece_eq (hz : zone i = zone j) (ht : taken i = taken j) : i = j :=
  Subtype.ext (Prod.ext hz ht)

variable (hk : (model G).keep G F u v T J)
include hk

theorem every_island (hp : Island (area G.h u) P) : ∃ i ∈ J, zone i = P := by
  obtain ⟨x,hx⟩ := hp.chain.1
  have he := hp.inside hx
  rw [occupied hk] at he
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
  exact ⟨i,hi,(selected_island hk hi).eq hp he hx⟩

theorem index_iff (i : Piece n) :
    i ∈ J ↔ Island (area G.h u) (zone i) ∧ taken i = incident (zone i) \ F := by
  refine ⟨fun hi => ⟨selected_island hk hi,used_eq hk hi⟩,fun hi => ?_⟩
  obtain ⟨j,hj,he⟩ := every_island hk hi.1
  have hn : j = i := piece_eq he (by rw [used_eq hk hj,he,hi.2])
  exact hn ▸ hj

theorem accepted : works G.m G.h F u := by
  refine ⟨fun e he => (hk.fixed he).2,fun P hp => ?_⟩
  obtain ⟨i,hi,rfl⟩ := every_island hk hp
  rw [← used_eq hk hi]
  exact (selected hk hi).2.1

theorem explicit_value :
    v = u + ∑ i ∈ J, grad n (fix (zone i) (taken i) G.m u) := by
  have he : v-u = ∑ i ∈ J, grad n (fix (zone i) (taken i) G.m u) :=
    hk.diff.trans (sum_congr rfl fun i hi => (selected hk hi).delta)
  rw [← he]
  abel

omit hk in
theorem determined (G : Dial (Bond n)) : (model G).Determined G := by
  intro F u v T J v' T' J' h h'
  have he : J = J' := by ext i; rw [index_iff h i,index_iff h' i]
  subst J'
  refine ⟨(explicit_value h).trans (explicit_value h').symm,?_,rfl⟩
  ext e
  rw [h.total_iff,h'.total_iff]

end AH.Park
