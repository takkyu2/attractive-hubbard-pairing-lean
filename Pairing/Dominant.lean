module

public import Pairing.ContactSum
public import Pairing.ScanEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The interior determinant with an explicit classical exponent -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

open Census Census.Group
variable [Fintype σ] {ε H : ℝ} {M n : ℕ} {S : Finset (Coord n)}

def direct (δ : I → X) (t U μ β : ℝ) (T : Record X N)
    (A : σ → Placed (Depth N (Sweep.width X I)) X) (a : I) (ε : ℝ) :=
  let W := lines δ t U μ β T
  let Q := pieces W A
  (pulled W A (spacetime δ t U μ β a T)).det ≠ 0 ∧
  |Real.log (pulled W A (spacetime δ t U μ β a T)).det -
    ∑ z, Real.log (Q z).volume - mainCost δ t U μ β T A| ≤ ε

theorem direct_bound {a : I} (hN : N = side n) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hμ : |μ+U/2| ≤ t) (hd : Simple δ) (h : Tiled ℛ Λ A)
    (hw : (spread I T A univ).card ≤ M*S.card) (hS : duration S (β*scale t U) ≤ H)
    (hf : faithful δ t U μ β T A a ε) :
    direct δ t U μ β T A a (ε + M * H * degree (Fintype.card I) * (dt N*(β*U/2))) := by
  refine ⟨hf.1, (abs_sub_le _ (Wick.Clock.drift P xs ys wt (ArrayCore.calm Λ A)) _).trans
    (add_le_add hf.2 ((contact_sum h hd hμ).trans ?_))⟩
  subst N
  apply (mul_le_mul_of_nonneg_right
    (whole_charge (I := I) (D := spread I T A univ) ht hβ hU (dilate_spec ht hU) hw hS)
    (by unfold dt; positivity : 0 ≤ dt (side n) * β * t)).trans
  rw [dilate_spec ht hU]
  exact le_of_eq (by field_simp)

end AH.Sweep.Panel

namespace AH.Census.Group
open Sweep.Panel
variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype B] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Records.Record X (side n)} {D : B → Bin n}
  {K L h M : ℕ} {t U μ β η ν E : ℝ}
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I

theorem Scan.direct (g : Scan e δ F c S D T K L h)
    (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hn : 0 ≤ ν) (hv : ν ≤ 1) (hμ : μ = chem d₀ t U ν)
    (hd : 48*degree d₀ ≤ Y) (hw : Group.width F M) (hS : duration S (β*scale t U) ≤ E)
    (hg : GapScales (dt (side n)*(β*U/2)) Y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/Y) (hη : 0 < η) (he : η ≤ 1/2) (a : I) :
    Sweep.Panel.direct δ t U μ β T (display e I F c S D T L) a
      (accuracy d₀ K M E Y + M * E * degree d₀ * (dt (side n)*(β*U/2))) := by
  obtain ⟨hr,_,_,hc⟩ := small_parameters ht hU (dilate_spec ht hU) hn hv hd
  rw [← hμ] at hc
  exact direct_bound rfl ht hU hβ ((le_mul_of_one_le_right (abs_nonneg _) hr).trans hc)
    g.simple g.tiled (g.volume hw) hS (g.estimate ht hU hβ hn hv hμ hd hw hS hg hl hη he a)

end AH.Census.Group
