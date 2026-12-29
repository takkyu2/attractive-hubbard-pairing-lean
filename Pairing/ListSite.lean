module

public import Pairing.ListCubic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise failure of the original supply from its joint ball certificate -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

open Cubic
variable {n k K : ℕ} {q : ℝ} {I : Type} [Fintype I]
  {a b : Cell n} {loc : I → Cell n} {cost : I → ℕ} {marks : Ω → Finset I}
  {L : Plan Link.src Link.dst (pins3 a b) η J} {x : Ω → L.Out}

omit [Fintype J] in
theorem one_site (hl : Labels loc cost K) (hq : 0 < q) (hq' : q ≤ 1)
    (hg : Grants μ marks 1 (fun i => (penny K q ^ cost i)^2))
    {U : Ω → Finset (Cell n)} (hu : ∀ o, Sheltered loc cost (marks o) (U o))
    (c : Cell n) : μ (fun o => bit (c ∈ U o)) ≤ q^2 := by
  let G := fun i => ({c} : Finset (Cell n)).filter fun y => gap y (loc i) ≤ 3*cost i
  have hd : Local loc cost (K+1) width G := by
    refine ⟨hl.pos,fun S l he => (hl.bound S l he).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _)),fun i => ?_,fun i y hy => ?_⟩
    · apply (card_filter_le ..).trans
      rw [card_singleton,width]; have := hl.pos i; omega
    have := (mem_filter.mp hy).2
    unfold width; omega
  have hq₂ : q^2 ≤ 1 := pow_le_one₀ hq.le hq'
  have hp : penny K q ≤ 1 := by
    have hh : (1:ℝ) ≤ bulk (K+1) width := by exact_mod_cast bulk_pos (K+1) width
    unfold penny toll
    exact div_le_one_of_le₀ ((pow_le_one₀ (sq_nonneg q) hq₂).trans (by linarith)) (by positivity)
  have hp' : 0 ≤ penny K q := (toll_pos _ _ (pow_pos hq 2)).le
  have he : Grants μ marks 1 (fun i => penny K q ^ cost i) := by
    intro R
    apply (hg R).trans
    rw [one_mul,one_mul]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ =>
      pow_le_of_le_one (pow_nonneg hp' _) (pow_le_one₀ hp' hp) (by norm_num)
  have hh := hd.law (pow_pos hq 2) hq₂ zero_le_one he {c}
  rw [card_singleton,pow_one,one_mul] at hh
  refine (μ.mono ?_).trans hh
  intro o
  refine bit_mono fun hc => singleton_subset_iff.mpr ?_
  obtain ⟨i,hi,hb⟩ := hu o c hc
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_singleton_self _,hb⟩⟩

omit [Fintype J] in
theorem Plan.Samples.with_pins (hl : Labels loc cost K)
    (hg : Grants μ marks 1 (fun i => (penny K q ^ cost i)^2))
    (hv : ∀ o, Sheltered loc cost (marks o) (L.need H (L.before (x o))))
    (hq : Scale q k) :
    μ (fun o => bit (¬L.goodPins H (L.before (x o)))) ≤ 1/8 := by
  let U := fun o => L.need H (L.before (x o))
  have he (o) : bit (¬L.goodPins H (L.before (x o))) ≤ bit (a ∈ U o) + bit (b ∈ U o) := by
    by_cases ha : a ∈ U o
    · rw [bit_true ha]; exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))
    by_cases hb : b ∈ U o
    · rw [bit_true hb]; exact (bit_le _).trans (le_add_of_nonneg_left (bit_nn _))
    have hx : L.goodPins H (L.before (x o)) := by rintro (_|_); exact ha; exact hb
    rw [bit_false (not_not.mpr hx),bit_false ha,bit_false hb,add_zero]
  have hh := one_site hl hq.pos.1 hq.pos.2.1 hg (U := U) hv
  refine (μ.mono he).trans ?_
  rw [μ.add]
  obtain ⟨δ,ε,hs⟩ := hq.data
  have hn : q^2 ≤ q := pow_le_of_le_one hq.pos.1.le hq.pos.2.1 (by norm_num)
  have h₀ : (1:ℝ) ≤ growth := by exact_mod_cast (show 1 ≤ growth by decide)
  have h₁ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ 2*q by have := hq.pos.1; positivity)
  linarith [hh a,hh b,hs.reject]

end AH.Label
