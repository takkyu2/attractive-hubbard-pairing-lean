module

public import Pairing.TapePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Control with arbitrary signs chosen according to the occupation record -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
open scoped Kronecker
namespace AH.Records
open Wire

section
variable {Ω α E V : Type} [Fintype Ω] [Fintype α] [Fintype E]
  (g : Network E V) (s : Ω → Finset E) (f : α → Ω → ℝ)
  (R : Finset E) (hs : ∀ x ω, f x ω ≠ 0 → Valid g R (s ω)) (c d : E → ℝ) (p : V → ℝ)
  (Z : ℝ) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 1 ≤ d i) (hz : 0 ≤ Z)
  (start : ∀ ω, R ⊆ s ω) (step : ∀ i, (∑ j ∈ g.next i, tilt g c p j * d j) ≤ d i)
  (closed : ∀ F, R ⊆ F → tips g F = ∅ → ∀ x ω, f x ω ≠ 0 → F ⊆ s ω →
    ∑ y, |partialSum s (f y) F| ≤ Z * ∏ i ∈ F, c i)
include hs hc hd hz start step closed
theorem grouped_bound :
    ∑ x, |∑ ω, f x ω| ≤ Z * (∏ i ∈ R, tilt g c p i) * ∏ i ∈ R, d i := by
  let σ (x : α) := if 0 ≤ ∑ ω, f x ω then (1:ℝ) else -1
  let G (x : α × Ω) := σ x.1 * f x.1 x.2
  let S (x : α × Ω) := s x.2
  have he (x : α × Ω) (hx : G x ≠ 0) : f x.1 x.2 ≠ 0 := (mul_ne_zero_iff.mp hx).2
  have hsum : ∑ x, G x = ∑ x, |∑ ω, f x ω| := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [G,← Finset.mul_sum,σ]
    split
    · rw [one_mul,abs_of_nonneg (by assumption)]
    rw [neg_one_mul,abs_of_neg (lt_of_not_ge (by assumption))]
  rw [← hsum]
  refine (le_abs_self _).trans (signed_bound g S G R (fun x hx => hs _ _ (he x hx))
    c d p Z hc hd hz (fun _ _ => start _) step ?_)
  intro F hr hu x hx hF
  apply le_trans _ (closed F hr hu _ _ (he x hx) hF)
  rw [partialSum,Fintype.sum_prod_type]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply sum_le_sum
  intro y _
  have hσ : |σ y| = 1 := by unfold σ; split <;> simp
  simp only [G,S,← mul_ite_zero,← Finset.mul_sum,abs_mul,hσ,one_mul,partialSum]
  exact le_rfl
end

variable {n m : ℕ} {X I W : Type} [Fintype X] [Fintype I] [Fintype W] [AddCommGroup X]
  {r : Wire.Pins n X W} {δ : I → X} {A B : Op X} {t U μ β u a z D : ℝ} {p : Node n X → ℝ}

def absolute (r : Wire.Pins n X W) (A B : Op X) (δ : I → X) (t U μ β u : ℝ) :=
  ∑ R : Tape n X, |(cycleProd (fun k => collect r A B δ t U μ β u k (R k))).trace|

theorem tape_bound (e : Insertions r A B) (hA : UnitCross A) (hB : UnitCross B)
    (hs : Simple δ) (hn : side n = m+m) (hm : 0 < m) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 < u*β*t) (hc : 256*Fintype.card I*(u*β*t) ≤ a)
    (hv : ∀ M : Sites X, 1/2 ≤ verticalPrice a M)
    (hd : Fintype.card (Fock X) * (1/2:ℝ)^(m+m) ≤ z)
    (hf : 0 ≤ factor0 X U β u) (hl : factor0 X U β u ≤ 1) (h₀ : 0 ≤ u*(β*U/2))
    (hp : ∀ (M : Sites X) (s : Bool), Priced m z (verticalPrice a M) (protectedStep δ t U μ β M s u))
    (hsm : Smooth δ p a) (hD : ∀ i, p (r.last,r.source i) - p (r.first,r.sink i) ≤ -D) :
    absolute r A B δ t U μ β u ≤ 16*z * (Real.exp (-D))^(Fintype.card W) *
      2^(Fintype.card W) := by
  unfold absolute
  simp_rw [← contribution_sum]
  apply (grouped_bound (net r.rays δ) (sel (W := W)) (contribution r A B δ t U μ β u)
    (initialSet n X I W) (fun _ _ ho => valid (traffic (recorded_rule e ho) hs))
    (cost a (u*β*t)) factor p (16*z) (cost_nn hb.le) factor_one (by positivity)
    (fun ω => prescribed ω.2 ω.1) (price r.rays δ ha ha' hb.le hc hsm)
    (fun _ _ hu _ _ ho hw => tape_cost hw hA hB (recorded_rule e ho) hu hs hv hd hf hl h₀ hb hp hn hm)).trans
  rw [initialSet,prod_image jump_inj.injOn,prod_image jump_inj.injOn]
  simp only [tilt,net,cost,Wire.dst,Wire.src,jumper,Pins.rays,one_mul,factor,prod_const,card_univ]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => Real.exp_le_exp.mpr (hD i)

theorem eventual_tape (W : Type) [Fintype W] (hs : Simple δ)
    (ht : 0 < t) (hU : 0 < U) (μ : ℝ) (hβ : 0 < β) (hc : 1024*Fintype.card I*t ≤ U) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (r : Wire.Pins n X W) (A B : Op X) (p : Node n X → ℝ) (D : ℝ),
    N = side n → side n = m+m → Insertions r A B → UnitCross A → UnitCross B →
    Smooth δ p (dt N * β * U/4) → (∀ i, p (r.last,r.source i) - p (r.first,r.sink i) ≤ -D) →
    absolute r A B δ t U μ β (dt N) ≤
      32*Z δ t U μ β * (Real.exp (-D))^(Fintype.card W) * 2^(Fintype.card W) := by
  have hz := Z_pos δ t U μ β
  filter_upwards [prepaid_prices δ t U μ β hU hβ,eventual_vertical (X := X) β U,
    eventual_quiet X (by positivity : 0 < 2*Z δ t U μ β),eventual_small (β*U/4),
    eventual_small (β*U/2*Fintype.card X),eventually_gt_atTop (0:ℕ)]
      with N hp hv hd ha h₀ hn n m r A B p d e f hi hA hB hsm hD
  have hm : 0 < m := by omega
  have he : N = m+m := e.trans f
  rw [he] at hd
  have hdt : 0 < dt N := by unfold dt; positivity
  rw [show 32 * Z δ t U μ β = 16 * (2 * Z δ t U μ β) by ring]
  apply tape_bound hi hA hB hs f hm (by positivity) (by positivity) _ (by positivity) _
    hv hd (sub_nonneg.mpr h₀) (sub_le_self _ (by positivity)) (by positivity)
    (fun M s => hp M s m he) hsm hD
  · linarith only [ha]
  nlinarith only [mul_le_mul_of_nonneg_left hc (mul_pos hdt hβ).le]

end AH.Records
