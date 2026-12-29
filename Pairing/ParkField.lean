module

public import Pairing.ParkRoots
import Mathlib.Tactic.Linarith

/-! # Components of a restricted current and separation from all other weights -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function


variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {w : Bond n → ℕ}

theorem patch_sum (J : Finset (Bond n → ℕ)) (ha : ∀ f ∈ J, ∀ g ∈ J, f ≠ g →
    aside (patch f) (patch g)) :
    patch (∑ f ∈ J, f) = J.biUnion patch :=
  patch_total J id (fun f hf g hg h => (ha f hf g hg h).disj)

theorem join_island {I : Type} {J : Finset I} {f : I → Finset (Site n)}
    (hc : ∀ i ∈ J, linked (f i))
    (ha : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → aside (f i) (f j)) (i : I) (hi : i ∈ J) :
    Island (J.biUnion f) (f i) := by
  refine ⟨hc i hi,fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩,?_⟩
  intro x hx y hy hd
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  constructor
  · intro h
    by_cases he : i = j
    · rwa [he]
    exact False.elim ((ha i hi j hj he x h y hy).not_ge hd)
  intro h
  by_cases he : k = i
  · rwa [← he]
  exact False.elim ((ha k hk i hi he x hx y h).not_ge hd)

theorem subfield {P : Finset (Site n)} (hp : Island (area h u) P) (hu : ∀ e ∈ F, u e = 0) :
    weight h (restrict (incident P \ F) u) = part (weight h u) P := by
  funext e
  rw [weight_restrict,part]
  by_cases he : e ∈ F
  · simp [he,weight,hu e he]
  by_cases h₀ : tail e ∈ P
  · simp [he,h₀]
  by_cases h₁ : head e ∈ P
  · have hz : weight h u e = 0 := by
      by_contra! hn
      have ht := origin (Nat.pos_of_ne_zero hn)
      exact h₀ ((hp.closed _ ht _ (hp.inside h₁) (unit e)).mpr h₁)
    simp [hz]
  simp [h₀,h₁]

theorem subarea (hp : Island (area h u) P) (hu : ∀ e ∈ F, u e = 0) :
    area h (restrict (incident P \ F) u) = P := by
  rw [area,subfield hp hu]
  exact cut_weight hp

theorem uses (hp : Island (area h u) P) (hu : ∀ e ∈ F, u e = 0) :
    (incident P \ F).Nonempty := by
  by_contra! he
  have hz : restrict (incident P \ F) u = 0 := by funext e; simp [restrict,he]
  have ht := subarea hp hu
  rw [hz,area,show weight h (0 : Bond n → ℤ) = 0 by funext e; simp [weight],patch_zero] at ht
  exact hp.chain.1.ne_empty ht.symm

end AH.Park
