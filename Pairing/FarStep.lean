module

public import Pairing.FarSolo
public import Pairing.FarSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Record observation for a long journey with fixed first and last move bins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Spectral Sweep.Beacon Heat Heat.Motion

variable {n l' m' : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {z₁ z₂ : Unit → Fin (side n)}
    {k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {V : Finset X} {A : Finset B} {R₀ q r C₀ : ℝ} {b d : B}
    {σ θ γ : ℝ} {x y : Unit → X}
    {Y₁ Y₂ Y₃ : Finset X} {E : Finset (Record X (side n))}
    {o : Unit → X} {T : Record X (side n)}
local notation "τ₀" => (β*scale t U)
local notation "v₀" => Heat.ticks D τ₀
local notation "Y" => dilate t U
local notation "𝓔" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂
local notation "𝓗" => ((1+6*η)^K * Real.exp (ν*partTime D A τ₀ +
      walkError (Fintype.card I) 1 M K Z'.card H η R (L*(dt (side n)*τ₀)) Y (dt (side n)*(β*U/2))))
local notation "𝓟" => Collection.Paid δ t U μ β H i G M K L a k' Z₁ S Z Z' V z₁ z₂ x y

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R₀ a₁ a₂ m' k' a Z₁ b') (he : ∀ j, F j = c → e j ∈ V)
    (cov : coversTime D A a₁ a₂) (ha₀ : a₁ ≤ a₂)
    (hR : 0 ≤ R) (hm : partTime D A (β*scale t U) ≤ ((a₂.val:ℝ)-a₁.val-L) *
      (dt (side n)*(β*scale t U)) + R)
include z he cov ha₀ hR hm

theorem Survey.journey (hq : 0 ≤ q) (hq' : q ≤ 1) (hb : b ≠ d)
    (hs : ∀ m, 2*(Fintype.card I:ℝ)*v₀ m ≤ 1)
    (hc : 𝓗 * (Heat.price I H q * Real.exp (-(q*r))) ≤ C₀) :
    ∃ g, 𝓟 g (C₀ * (debit I (v₀ b) * debit I (v₀ d))) ∧
      ∀ T, r ≤ mileage G (y () - x ()) →
        (∃ o, 𝓔 x y o T ∧ o.1 () b ≠ none ∧ o.1 () d ≠ none) → 1 ≤ g T := by
  let P (s : Word B I) := if r ≤ mileage G (y () - x ()) then trip b d s else 0
  have hp (s) : 0 ≤ P s := by unfold P; split; exact trip_nn ..; exact le_rfl
  have ht : 0 ≤ τ₀ := mul_nonneg z.hβ.le (by
    have := z.ht
    have := z.hU
    unfold scale
    positivity)
  have hn (j) : 0 ≤ v₀ j := by unfold Heat.ticks duration dt; positivity
  have hh : 0 ≤ 𝓗 := by have := z.hη; positivity
  have hu := (partTime.le_full z.band.fill A ht).trans z.hS
  have h₀ := mul_nonneg (debit_nn I (hn b)) (debit_nn I (hn d))
  have hp' : bridgeWord (partialBins D A) δ τ₀ (x ()) (y ()) P ≤
      debit I (v₀ b) * debit I (v₀ d) * (Heat.price I H q * Real.exp (-(q*r))) := by
    by_cases hr : r ≤ mileage G (y () - x ())
    · simpa only [P,ite_eq_left hr] using trip_bound G hq hq' hn hs hu hb hr
    simp only [P,ite_eq_right hr,bridgeWord,ite_self,zero_mul,sum_const_zero]
    exact mul_nonneg h₀ (mul_nonneg (Heat.price_pos ..).le (Real.exp_pos _).le)
  have bound := (mul_le_mul_of_nonneg_left hp' hh).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hc h₀))
  obtain ⟨g,hg,hg'⟩ := z.solo (Z := Z) (Z' := Z') (α₁ := α₁) (α₂ := α₂) (i := i)
    (G := G) (z₁ := z₁) (z₂ := z₂) (x := x) (y := y) he cov ha₀ hR hm P hp bound
  refine ⟨g,hg,?_⟩
  rintro T hr ⟨o,ho,hb',hd'⟩
  exact hg' T ⟨o,ho,by simp [P,hr,trip,move,hb',hd']⟩

end AH.Census.Group
