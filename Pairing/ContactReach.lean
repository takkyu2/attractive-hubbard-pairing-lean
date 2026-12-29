module

public import Pairing.ContactTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bound for a return at a sampled cut in a diffusive time window -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
open Stopping

variable {D : Finset (Log B I)} {S T : Finset B} {w : Word B I}
  {𝒮 : Finset (Finset B)} {F : Finset B → Word B I → Prop}

variable {A : Type} [Fintype A] (window : A → Finset B) (site : A → X) (dues : A → ℝ)

variable {K : ℝ}
local notation "d₁" => Fintype.card I
local notation "α₀" => floorMass I

theorem keep_mesh (I : Type) [Fintype I] (hu : ∀ b, 0 ≤ u b) (S : Finset B) :
    mesh I (keep S u) ≤ mesh I u := by
  refine sum_le_sum fun b _ => pow_le_pow_left₀
    (mul_nonneg (by positivity) (keep_nn hu S b))
    (mul_le_mul_of_nonneg_left (keep_le hu _ _) (by positivity)) 2

theorem near_sample (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 1 ≤ σ) (hL : σ ≤ L) (hK : K ≤ slowness I * σ)
    (hm : mesh I u ≤ α₀/(4*σ^d₁))
    (hd : ∀ i, 8*σ*|p i| ≤ 1)
    (ht : 2*σ^2 ≤ elapsed u S) (ht' : elapsed u S ≤ 4*σ^2)
    (x : X) (hx : (Spectral.width (g.lay.symm x):ℝ) ≤ K*σ) :
    nearMass I (K+1)/σ^d₁ ≤ massAt δ (drift p) (keep S u) x := by
  have hs' := zero_lt_one.trans_le hs
  obtain ⟨v,hv,he⟩ := nearest_site g x
  have hx' (i) : |(v i:ℝ)| ≤ K*σ := (he i).le.trans
    ((Nat.cast_le.mpr (le_sup (f := fun i => Spectral.dist (g.lay.symm x i)) (mem_univ i))).trans hx)
  have hV (i) : |(v i:ℝ)| ≤ slowness I * σ^2 :=
    (hx' i).trans ((mul_le_mul_of_nonneg_right hK hs'.le).trans_eq (by ring))
  have h₁ (b) := (mul_le_mul_of_nonneg_left (keep_le hu S b)
    (show 0 ≤ 2*d₀ by positivity)).trans (hl b)
  rw [← keep_total] at ht ht'
  have hT : 0 ≤ ∑ b, keep S u b := sum_nonneg fun _ _ => keep_nn hu S _
  rw [← hv]
  refine near_mean g (keep_nn hu _) h₁ hs hL ht ht' hV ((keep_mesh I hu _).trans hm) hp ?_
  intro i
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hT)]
  linarith only [hx' i,mul_le_mul_of_nonneg_right ht' (abs_nonneg (p i)),
    mul_le_mul_of_nonneg_left (hd i) hs'.le]

theorem later_low (hp : ∀ i, |p i| ≤ 1/2)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 1 ≤ σ) (hL : σ ≤ L) (hK : K ≤ slowness I*σ)
    (hm : mesh I u ≤ α₀/(4*σ^d₁)) (hd : ∀ i, 8*σ*|p i| ≤ 1)
    {a : Log B I} (h : a.1 ⊆ T)
    (ht : 2*σ^2 ≤ elapsed u T - elapsed u a.1)
    (ht' : elapsed u T - elapsed u a.1 ≤ 4*σ^2)
    (x : X) (hx : (Spectral.width (g.lay.symm (x-walked δ a.1 a.2)):ℝ) ≤ K*σ) :
    nearMass I (K+1)/σ^d₁ ≤ later δ (drift p) u a T x := by
  have he : elapsed u (T \ a.1) = elapsed u T - elapsed u a.1 := by
    rw [eq_sub_iff_add_eq,elapsed,elapsed,elapsed,sum_sdiff h]
  rw [later,ite_eq_left h]
  exact near_sample g hp hu hl hs hL hK hm hd (ht.trans_eq he.symm) (he.le.trans ht') _ hx

end AH.Census.Group.Heat.Motion
