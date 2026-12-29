module

public import Pairing.ParkTrail
import Mathlib.Tactic.Linarith

/-! # Every connected set is visited by a walk with twice as many steps as vertices -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

theorem linked.extend (hp : linked P) (h : Q ⊂ P) (hq : Q.Nonempty) :
    ∃ x ∈ Q, ∃ y ∈ P, y ∉ Q ∧ dist x y ≤ 1 := by
  by_contra! hn
  have hs : stable P Q := by
    intro a ha b hb hd
    constructor
    · exact fun h' => Classical.byContradiction fun hh => (hn a h' b hb hh).not_ge hd
    intro h'
    exact Classical.byContradiction fun hh => (hn b h' a ha hh).not_ge ((dist_symm _ _).trans_le hd)
  obtain ⟨z,hz⟩ := hq
  exact h.2 (fun y hy => (hp.2 _ hs z (h.1 hz) y hy).mp hz)

theorem linked.grow (hp : linked P) (hs : Q ⊆ P) (ht : Q ∈ trail x (2*Q.card)) :
    P ∈ trail x (2*P.card) := by
  induction hn : P.card-Q.card using Nat.strong_induction_on generalizing Q with
  | ind k ih =>
    by_cases h : P ⊆ Q
    · rwa [Subset.antisymm h hs]
    obtain ⟨a,ha,y,hy,hy',hd⟩ := hp.extend (show Q ⊂ P from ⟨hs,h⟩) ⟨x,trail_start ht⟩
    have hi : insert y Q ⊆ P := insert_subset hy hs
    have hj := card_insert_of_notMem hy'
    have hk := card_le_card hi
    apply ih (P.card-(insert y Q).card) (by omega) hi _ rfl
    rw [hj,Nat.mul_add,Nat.mul_one]
    exact detour ht ha hd

theorem linked.walk (hp : linked P) (hx : x ∈ P) : P ∈ trail x (2*P.card) := by
  have h : ({x} : Finset (Site n)) ∈ trail x 0 := by simp [trail]
  apply hp.grow (singleton_subset_iff.mpr hx)
  simpa using detour h (mem_singleton_self _) (by simp : dist x x ≤ 1)

end AH.Park
