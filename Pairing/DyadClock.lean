module

public import Pairing.DyadWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The good-scale condition at every possible first contact time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
open Stopping

variable {h : ℕ → ℝ}

def rhythm (d : B → ℕ) (u : B → ℝ) (h : ℕ → ℝ) (m : ℕ) (K : ℝ) (w : Word B I) :=
  ∀ S ∈ cuts d, ∃ e : Fin m ↪ ℕ, ∀ j, e j < 2*m ∧
    ∀ T ∈ cuts d, S ⊆ T → elapsed u T - elapsed u S ≤ 4*(h (e j))^2 →
      ∀ i, |(lifted (T \ S) w i:ℝ)| ≤ K * h (e j)

omit [Fintype I] [Fintype B] in
theorem drop_drift (hu : ∀ b, 0 ≤ u b) (hs : 1 ≤ σ) (hst : S ⊆ T)
    (ht : elapsed u T - elapsed u S ≤ 4*σ^2)
    (i : I) (hi : 8*σ*|p i| ≤ 1) (he : |dev p u (T \ S) w i| ≤ 8*K*σ) :
    |(lifted (T \ S) w i:ℝ)| ≤ (8*K+1)*σ := by
  have h₁ : elapsed u (T \ S) ≤ 4*σ^2 := by
    rw [show elapsed u (T \ S) = elapsed u T - elapsed u S from sub_eq_iff_eq_add.mpr
      (sum_sdiff hst).symm |>.symm]
    exact ht
  have hn : 0 ≤ elapsed u (T \ S) := sum_nonneg fun _ _ => hu _
  have h₂ : |2*elapsed u (T \ S)*p i| ≤ σ := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*elapsed u (T \ S))]
    linarith only [mul_le_mul_of_nonneg_right hi (zero_le_one.trans hs),
      mul_le_mul_of_nonneg_right h₁ (abs_nonneg (p i))]
  have e := (abs_add_le (dev p u (T \ S) w i) (2*elapsed u (T \ S)*p i)).trans (add_le_add he h₂)
  rw [dev,sub_add_cancel] at e
  exact e.trans_eq (by ring)

theorem peaks_rhythm (hu : ∀ b, 0 ≤ u b) (hs : ∀ j, 1 ≤ h j)
    (hp : ∀ j < 2*m, ∀ i, 8*h j*|p i| ≤ 1) (ht : Θ < n)
    (hg : ∀ a : Fin n, manyPeaks (cuts d) p u (bands d u a.val h) h m K w) :
    rhythm d u h m (8*K+1) w := by
  intro S hS
  have he : 0 ≤ elapsed u S := sum_nonneg fun _ _ => hu _
  let a : Fin n := ⟨⌊elapsed u S⌋₊,by
    exact Nat.floor_lt he |>.mpr ((elapsed_le hu S).trans_lt ht)⟩
  have ha : (a.val:ℝ) ≤ elapsed u S := Nat.floor_le he
  have ha' : elapsed u S < a.val+1 := Nat.lt_floor_add_one _
  obtain ⟨e,he⟩ := hg a
  refine ⟨e,fun j => ⟨(he j).1,?_⟩⟩
  intro T hT hst hti i
  have h₀ := hs (e j)
  have hh := one_le_pow₀ h₀ (n := 2)
  have hw := (he j).2
  rw [bands] at hw
  apply drop_drift hu h₀ hst hti i (hp _ (he j).1 i)
  refine (dev_interval hst hS hT (period_sub (c := a.val+6*(h (e j))^2) hu hS hT ha (by linarith only [hti,ha',hh])) i).trans ?_
  · exact (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def rhythmCost (I : Type) [Fintype I] (n m : ℕ) (K : ℝ) :=
  n * ((shellCost I)^(2*m) * Real.exp (-(K*m)))

theorem rhythm_bound (hp : ∀ i, |p i| ≤ 1/2) (hu : ∀ b, 0 ≤ u b)
    (hc : ∀ b, u b ≤ 1) (hi : Function.Injective d) (hs : ∀ j, 1 ≤ h j)
    (hd : ∀ j, 2*h j ≤ h (j+1)) (hK : 0 ≤ K)
    (hr : ∀ j < 2*m, ∀ i, 8*h j*|p i| ≤ 1) (ht : Θ < n) :
    restricted (drift p) u (fun w => ¬rhythm d u h m (8*K+1) w) ≤ rhythmCost I n m K := by
  apply (union_le (drift_nn hp) hu
    (fun a : Fin n => fun w => ¬manyPeaks (cuts d) p u (bands d u a.val h) h m K w)
      (fun w hw => not_forall.mp (fun h => hw (peaks_rhythm hu hs hr ht h)))).trans
  apply (sum_le_sum fun a _ => bands_peaks hp hu hc hi hs hd a.val m hK).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,rhythmCost]

end AH.Census.Group.Heat.Motion
