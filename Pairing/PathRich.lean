module

public import Pairing.ScanCloud
public import Pairing.PathCycle
import Mathlib.Tactic.Linarith

/-! # A negative cycle for a bounded current must be rich in pinned sites -/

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

theorem circuit_length (hc : (network n).Circuit W) : W.card ≤ (points W).card := by
  rw [← card_image_of_injOn hc.unique]
  refine card_le_card ?_
  rintro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  exact points_src ht

theorem Obstruction.dense (ho : Obstruction 10 R p W) (hp : ∀ e, (p e).natAbs ≤ 2) :
    rich 2 (ends R) (points W) := by
  have he : flux W p ≤ (W.card:ℤ)*2 := by
    have hh (a : Turn n) : signed p a ≤ 2 := by
      apply (signed_le ..).trans
      rw [abs_int]
      have := hp a.1
      omega
    simpa only [flux,sum_const,nsmul_eq_mul] using sum_le_sum (s := W) (fun a _ => hh a)
  have ht := ho.excess.trans_le he
  have hl := circuit_length ho.loop
  have hs := spare W R
  have hc := loose_size W R
  exact ⟨circuit_chain ho.loop,by omega⟩

theorem rich.far (hp : rich 2 D P) (hx : x ∈ P) (hy : y ∉ cloud 6 D) :
    2*P.card < dist x y := by
  by_contra! hh
  obtain ⟨Q,hq,hs,hz,he⟩ := hp.1.across hx y
  apply hy
  refine rich.into (P := Q) ⟨hq,?_⟩ hz
  have ha := hp.2.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_right hs)))
  omega

theorem start_in (he : e ∈ S) : e.1 ∈ ends S := by
  rcases e with ⟨x,i⟩
  cases i
  · simpa using ends_tail he
  simpa using ends_head he

end AH.Park
