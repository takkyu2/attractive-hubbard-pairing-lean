module

public import Pairing.VeilPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unions of two exceptional regions without any independence assumption -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

def tighten (p : ℝ) := (p/2)^2

theorem price_union (hp : 0 ≤ p) (S : Finset (Spot C)) :
    (2:ℝ)^S.card * fee (p/2) S ≤ fee p S := by
  rw [← prod_const,fee,fee,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun s _ => ?_
  have he : (2:ℝ) ≤ 2^rad s := le_self_pow₀ (by norm_num) (by unfold rad; omega)
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (p/2)^rad s)).trans ?_
  rw [← mul_pow,show (2:ℝ)*(p/2) = p by ring]

theorem Joint.union (h : Joint μ d E (tighten p)) (hf : Joint μ d F (tighten p))
    (hp : 0 ≤ p) : Joint μ d (fun o s => E o s ∨ F o s) p := by
  intro S hs
  refine le_trans (μ.mono (split_seen E F S)) ?_
  rw [μ.total (fun T o => seen E T o * seen F (S \ T) o)]
  refine le_trans (sum_le_sum (fun T ht =>
    pair_fee (p := p/2) h hf (by positivity) hs (mem_powerset.mp ht))) ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact price_union hp S

theorem Rare.union (h : Rare μ d X (tighten p)) (hf : Rare μ d Y (tighten p)) (hp : 0 ≤ p) :
    Rare μ d (fun o => X o ∪ Y o) p := by
  obtain ⟨E,k,he,hj⟩ := h
  obtain ⟨F,l,hf,hk⟩ := hf
  refine ⟨_,max k l,⟨?_,?_⟩,hj.union hk hp⟩
  · intro o s hs
    exact hs.elim (fun hh => (he.bound _ _ hh).trans_le (le_max_left ..))
      (fun hh => (hf.bound _ _ hh).trans_le (le_max_right ..))
  intro o x hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i,hi⟩ := he.covers _ _ hx
    exact ⟨i,.inl hi⟩
  obtain ⟨i,hi⟩ := hf.covers _ _ hx
  exact ⟨i,.inr hi⟩

end AH.Veil
