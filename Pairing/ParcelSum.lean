module

public import Pairing.ParcelTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous witnesses with two possible types and nonuniform costs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Parcel
open Records


variable {C Ω : Type} [Fintype C] {r : C → ℕ} {f : Ω → ℝ} {Z q : ℝ}
  {P Q : Ω → C → Prop} {s : Finset C} {E : Finset Ω}

def joint (f : Ω → ℝ) (Z q : ℝ) (r : C → ℕ) (P : Ω → C → Prop) :=
  ∀ s : Finset C, s.Nonempty → ∀ E : Finset Ω, (∀ x ∈ E, ∀ c ∈ s, P x c) →
    ∑ x ∈ E, f x ≤ Z*q^(∑ c ∈ s, r c)

variable [Nonempty C]
local notation "R" => (∑ c, r c)

theorem joint.major (hp : joint f (2*Z) (q^2) r P) (hz : 0 ≤ Z) (hq : 0 ≤ q) (hw : q ≤ 1)
    (hr : ∀ c, 0 < r c) (hs : R ≤ 2*∑ c ∈ s, r c) (he : ∀ x ∈ E, ∀ c ∈ s, P x c) :
    ∑ x ∈ E, f x ≤ 2*Z*q^R := by
  have h : s.Nonempty := by
    by_contra! hh
    have hR : 0 < R := sum_pos (fun c _ => hr c) univ_nonempty
    rw [hh,sum_empty,mul_zero] at hs
    omega
  refine (hp s h E he).trans ?_
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hw hs) (by positivity)

theorem joint.mix (hp : joint f (2*Z) (q^2) r P) (hf : joint f (2*Z) (q^2) r Q)
    (hz : 0 ≤ Z) (hq : 0 ≤ q) (hw : q ≤ 1) (hr : ∀ c, 0 < r c)
    (he : ∀ x ∈ E, ∀ c, P x c ∨ Q x c) :
    ∑ x ∈ E, f x ≤ Z*(4*q)^R := by
  let a x := univ.filter (P x)
  have ha : ∀ x ∈ E, a x ∈ (univ : Finset C).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [← sum_fiberwise_of_maps_to ha]
  have h (s : Finset C) : ∑ x ∈ E with a x = s, f x ≤ 2*Z*q^R := by
    by_cases hs : R ≤ 2*∑ c ∈ s, r c
    · apply hp.major hz hq hw hr hs
      intro x hx c hc
      rw [← (mem_filter.mp hx).2] at hc
      exact (mem_filter.mp hc).2
    have h' : R ≤ 2*∑ c ∈ sᶜ, r c := by
      have := sum_add_sum_compl s r
      omega
    apply hf.major hz hq hw hr h'
    intro x hx c hc
    rw [← (mem_filter.mp hx).2] at hc
    exact (he x (mem_filter.mp hx).1 c).resolve_left fun hu =>
      mem_compl.mp hc (mem_filter.mpr ⟨mem_univ _,hu⟩)
  apply (sum_le_sum fun s _ => h s).trans
  rw [sum_const,card_powerset,card_univ,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  have hR : 0 < R := sum_pos (fun c _ => hr c) univ_nonempty
  have hl : Fintype.card C ≤ R := by
    simpa using sum_le_sum (s := (univ : Finset C)) (f := fun _ => 1) (g := r)
      fun c _ => (hr c : 1 ≤ r c)
  have h₁ : (2:ℝ)^Fintype.card C * 2 ≤ 4^R := by
    rw [← pow_succ,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ = (2^Fintype.card C * 2)*(Z*q^R) := by ring
    _ ≤ 4^R*(Z*q^R) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by ring

end AH.Census.Group.Parcel
