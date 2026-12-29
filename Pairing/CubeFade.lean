module

public import Pairing.CubeCritical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A summable cost for connected sets from one route to the other -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

def fade (r : ℕ) := (1/2:ℝ)^(r/32)

def nearby (x : Cell n) (C : Finset (Cell n)) := ∑ y ∈ C, fade (gap x y)

theorem fade_pos (r : ℕ) : 0 < fade r := by unfold fade; positivity
theorem nearby_nn (x : Cell n) (C : Finset (Cell n)) : 0 ≤ nearby x C :=
  sum_nonneg fun _ _ => (fade_pos _).le

theorem close_cost (hp : linked P) (hx : x ∈ P) (hc : meets P C) :
    (1/2:ℝ)^P.card ≤ nearby x C := by
  obtain ⟨y,hy,h⟩ := hc
  have he : gap x y / 32 ≤ P.card := by have := hp.close hx hy; omega
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) he).trans
    (single_le_sum (f := fun y => fade (gap x y)) (fun _ _ => (fade_pos _).le) h)

def animals (x : Cell n) (D C : Finset (Cell n)) :=
  univ.filter fun P : Finset (Cell n) => linked P ∧ x ∈ P ∧ Disjoint D P ∧ meets P C

@[simp] theorem animal : P ∈ animals x D C ↔ linked P ∧ x ∈ P ∧ Disjoint D P ∧ meets P C :=
  by simp [animals]

def choices := ((33:ℕ)^4)^2

theorem count (x : Cell n) (D C : Finset (Cell n)) (r : ℕ) :
    ((animals x D C).filter fun P => P.card = r).card ≤ choices^r := by
  have hs : (animals x D C).filter (fun P => P.card = r) ⊆ trail x (2*r) := by
    intro P hp
    obtain ⟨hh,rfl⟩ := mem_filter.mp hp
    exact (animal.mp hh).1.walk (animal.mp hh).2.1
  rw [choices,← pow_mul]
  exact (card_le_card hs).trans (trail_size ..)

theorem half_sum (r : ℕ) : ∑ k ∈ range r, (1/2:ℝ)^k ≤ 2 := by
  have he : ∑ k ∈ range r, (1/2:ℝ)^k = 2 - 2*(1/2:ℝ)^r := by
    induction r with
    | zero => norm_num
    | succ r ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem fade_sum (hg : 0 ≤ g) (hc : choices*g ≤ ε/4) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (x : Cell n) (D C : Finset (Cell n)) :
    ∑ P ∈ animals x D C, g^P.card ≤ 2*ε*nearby x C := by
  have ha : ∀ P ∈ animals x D C, P.card ∈ range (Fintype.card (Cell n)+1) :=
    fun P _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  rw [← sum_fiberwise_of_maps_to ha]
  have h₁ (r) (_ : r ∈ range (Fintype.card (Cell n)+1)) :
      ∑ P ∈ (animals x D C).filter (fun P => P.card = r), g^P.card ≤
        (1/2:ℝ)^r * (ε*nearby x C) := by
    have hn := nearby_nn x C
    let V := (animals x D C).filter (fun P => P.card = r)
    rcases V.eq_empty_or_nonempty with hv|⟨P,hp⟩
    · change (∑ P ∈ V, g^P.card) ≤ _
      rw [hv,sum_empty]; positivity
    obtain ⟨ha,rfl⟩ := mem_filter.mp hp
    obtain ⟨hl,hx,_,hm⟩ := animal.mp ha
    have h₂ := close_cost hl hx hm
    have h₃ := pow_le_of_le_one he he' (card_pos.mpr hl.1).ne'
    have h₄ : (V.card:ℝ) ≤ (choices:ℝ)^P.card := by exact_mod_cast count x D C P.card
    apply (sum_le_sum (g := fun _ => g^P.card) (fun _ h => by rw [(mem_filter.mp h).2])).trans
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h₄ (pow_nonneg hg _)).trans ?_
    rw [← mul_pow]
    apply (pow_le_pow_left₀ (by positivity) hc P.card).trans
    rw [show ε/4 = (1/2)*(ε*(1/2)) by ring,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₃ h₂ (by positivity) he) (by positivity)
  refine (sum_le_sum h₁).trans ?_
  rw [← sum_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (half_sum _) (mul_nonneg he (nearby_nn ..))

end AH.Cubic
