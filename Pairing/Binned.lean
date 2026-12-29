module

public import Pairing.BinField
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the errors over an entire band without multiplying by the number of bins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T

variable {v : Coord n} {p q : Bool} {a a' d d' : Strip X I (side n)}

local notation "𝒜" => display e I F c S D T L

variable [Fintype B] [Fintype J] {ν τ E D₀ : ℝ} {M : ℕ}
local notation "d₀" => Fintype.card I
local notation "τ₀" => (β*scale t U)

omit [Fintype J] in
theorem costs (F : J → C) (c : C) (D : B → Bin n) (R : Tape n J)
    (hk : (moving F c D R).card ≤ K) (hE : 0 ≤ E)
    (hcap : ∀ i, (2:ℝ)^K * duration (D i).indices τ ≤ 2*E) :
    ∑ i, costBin F c (D i) R τ ≤ K * (2*E/2^K) := by
  have he : ∑ i, costBin F c (D i) R τ =
      ∑ i ∈ moving F c D R, duration (D i).indices τ := by
    rw [moving,sum_filter]
    exact sum_congr rfl fun i _ => by by_cases hh : stays F c (D i) R <;> simp [costBin,hh]
  rw [he]
  have hh (i) : duration (D i).indices τ ≤ 2*E/2^K :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).le.trans (hcap i))
  apply (sum_le_sum fun i _ => hh i).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)

def binned (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (D : B → Bin n)
    (u : B → Bits J) (ν τ : ℝ) :=
  ∑ i, gas e δ F c (u i) ν (duration (D i).indices τ)

def binError (d M K : ℕ) (E η : ℝ) := costFactor d M * (8*η*E + K * (2*E/2^K))

section
variable (g : Metered e F c S D T K L h t U β η)
  (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hn : 0 ≤ ν) (hv : ν ≤ 1)
  (hη : 0 < η)
  (hw : Group.width F M) (hd : Simple δ) (hf : Fine D₀ η (dilate t U))
  (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)

include g ht hU hβ hn hv hη hw hd hf hg

theorem Metered.binned_bound (hp : fills S D) (hs : ∀ i, Straight (D i))
    (hE : 0 ≤ E) (hS : duration S τ₀ ≤ E)
    (hl : ∀ i, D₀ ≤ duration (D i).indices τ₀)
    (hc : ∀ i, (2:ℝ)^K * duration (D i).indices τ₀ ≤ 2*E)
    (u : B → Bits J) (hu : ∀ i, readsWhenStill F c (D i) Φ (u i)) :
    |2 * mainCost δ t U (chem d₀ t U ν) β T 𝒜 -
      binned e δ F c D u ν τ₀| ≤ binError d₀ M K E η := by
  rw [two_color e F c T L hp δ,binned,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ =>
    g.bin_field ht hU hβ hn hv hη hw hd hf hg i (hs i) (hp.1.sub i)
      (hl i) (u i) (hu i))).trans ?_)
  rw [← mul_sum,sum_add_distrib,← mul_sum,hp.duration,binError]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hS (by positivity))
    (costs F c D Φ g.count hE hc)) (factor_nn ..)

end

variable (g : Prepared e δ F c S D T K L h t U β η)
  (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (hn : 0 ≤ ν) (hv : ν ≤ 1)
  (hη : 0 < η) (he : η ≤ 1/2)
  (hw : Group.width F M) (hd : Simple δ) (hf : Fine D₀ η (dilate t U))
  (hg : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h)

include g ht hU hβ hn hv hη he hw hd hf hg

theorem Prepared.binned_bound (hp : fills S D) (hs : ∀ i, Straight (D i))
    (hE : 0 ≤ E) (hS : duration S τ₀ ≤ E)
    (hl : ∀ i, D₀ ≤ duration (D i).indices τ₀)
    (hc : ∀ i, (2:ℝ)^K * duration (D i).indices τ₀ ≤ 2*E)
    (u : B → Bits J) (hu : ∀ i, readsWhenStill F c (D i) Φ (u i)) :
    |2 * mainCost δ t U (chem d₀ t U ν) β T 𝒜 -
      binned e δ F c D u ν τ₀| ≤ binError d₀ M K E η :=
  (g.metered ht hU hβ hη (by linarith only [he]) hg).binned_bound ht hU hβ hn hv hη hw hd hf hg
    hp hs hE hS hl hc u hu

end AH.Census.Group
