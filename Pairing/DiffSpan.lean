module

public import Pairing.DiffReach
import Mathlib.Tactic.Linarith

/-! # A path with few free edges has a dense connected support -/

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

def loose (W : Finset (Turn n)) (L : Finset (Bond n)) :=
  W.filter fun a => a.1 ∉ L

theorem limits_sum (W : Finset (Turn n)) (L : Finset (Bond n)) (h : ℕ) :
    ∑ a ∈ W, limits L h a.1 = (h:ℤ)*(loose W L).card := by
  have he (a : Turn n) : limits L h a.1 = if a.1 ∉ L then (h:ℤ) else 0 := by
    unfold limits
    split <;> simp [*]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,loose]
  rw [mul_comm]

theorem loose_cover (W : Finset (Turn n)) (L : Finset (Bond n)) :
    foot (loose W L) = foot W \ L := by
  ext e
  simp [foot_mem,mem_sdiff,loose,exists_and_right]

theorem loose_size (W : Finset (Turn n)) (L : Finset (Bond n)) :
    (foot W \ L).card ≤ (loose W L).card := by
  rw [← loose_cover]
  exact card_image_le

theorem spare (W : Finset (Turn n)) (L : Finset (Bond n)) :
    (points W).card ≤ (points W ∩ ends L).card + 2*(foot W \ L).card := by
  have hs : points W ⊆ (points W ∩ ends L) ∪ ends (foot W \ L) := by
    intro z hz
    obtain ⟨e,he,he'⟩ := ends_mem.mp hz
    by_cases h : e ∈ L
    · exact mem_union_left _ (mem_inter.mpr ⟨hz,ends_mem.mpr ⟨_,h,he'⟩⟩)
    exact mem_union_right _ (ends_mem.mpr ⟨_,mem_sdiff.mpr ⟨he,h⟩,he'⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left (ends_size _) _))

theorem loose_span (W W' : Finset (Turn n)) (t : Turn n) (L : Finset (Bond n)) (K : ℕ) :
    (K:ℤ)*(loose (W ∪ insert t W') L).card ≤
      (∑ a ∈ W, limits L K a.1) + limits L K t.1 + ∑ a ∈ W', limits L K a.1 := by
  rw [← limits_sum]
  let f (a : Turn n) := limits L K a.1
  have hn (a) : 0 ≤ f a := by unfold f limits; split <;> omega
  have ha : ∑ a ∈ insert t W', f a ≤ f t + ∑ a ∈ W', f a := by
    by_cases ht : t ∈ W'
    · rw [insert_eq_of_mem ht]; exact le_add_of_nonneg_left (hn _)
    rw [sum_insert ht]
  have hb : (∑ a ∈ W ∪ insert t W', f a) + (∑ a ∈ W ∩ insert t W', f a) =
      (∑ a ∈ W, f a) + ∑ a ∈ insert t W', f a := sum_union_inter
  have hc : 0 ≤ ∑ a ∈ W ∩ insert t W', f a := sum_nonneg fun a _ => hn a
  change (∑ a ∈ W ∪ insert t W', f a) ≤ (∑ a ∈ W, f a) + f t + ∑ a ∈ W', f a
  omega

end AH.Park
