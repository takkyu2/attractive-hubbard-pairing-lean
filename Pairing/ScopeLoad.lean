module

public import Pairing.ScopeTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A common cap on effective seed density in both dimensions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "d₀" => (Fintype.card I:ℝ)
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)

local notation "Γ₇" => regime I m σ
local notation "w₇" => runway I m σ
local notation "R₇" => ((m:ℝ)^2 * w₇)
local notation "δ₇" => Gauge.n Γ₇

variable {j k : ℕ}

variable {Z : ℝ}
local notation "T₅" => allowance I m σ

def scanTime (I : Type) [Fintype I] := 6+8*(Fintype.card I:ℝ)*Real.exp 1

def reference (I : Type) [Fintype I] :=
  if Fintype.card I = 2 then baseRing I else Real.exp (-(2*(Fintype.card I:ℝ))*1)

def fill (I : Type) [Fintype I] (m : ℕ) : ℝ :=
  if Fintype.card I = 2 then m else 1

def limitDensity (I : Type) [Fintype I] :=
  unitMark I * reference I / (4*scaleCost I*scanTime I)

theorem fill_one (hm : 1 ≤ x₀) : 1 ≤ fill I m := by
  rw [fill]
  split; exact hm; exact le_rfl

theorem scanTime_pos (I : Type) [Fintype I] : 0 < scanTime I := by
  unfold scanTime; positivity

theorem limitDensity_pos (I : Type) [Fintype I] : 0 < limitDensity I := by
  have hr : 0 < reference I := by
    unfold reference
    split
    · exact near_pos _ _
    exact Real.exp_pos _
  have := scaleCost_pos I
  have := scanTime_pos I
  exact div_pos (mul_pos (unitMark_pos _) hr) (by positivity)

theorem density_eq : limitDensity I * (4*scaleCost I*scanTime I) * fill I m = T₅ := by
  have := scaleCost_pos I
  have := scanTime_pos I
  rw [limitDensity,div_mul_cancel₀ _ (by positivity),allowance,divisor,reference,fill]
  split <;> simp [regime,baseRing]
  ring

variable (h : Broad I m σ D)
include h

theorem Broad.scanTime_cap (ht : T ≤ 4*σ^2) :
    (if d₁ = 2 then T else (δ₇:ℝ)+debit I T) ≤ scanTime I * σ^2 := by
  have hv := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*d₀*Real.exp 1)
  have ht' := regime_short (m := m) (I := I) h.window.big
  unfold scanTime
  split
  · linarith only [ht,sq_nonneg σ,show 0 ≤ d₀*Real.exp 1*σ^2 by positivity]
  unfold debit
  linarith only [hv,ht']

theorem Broad.budget (ht : T ≤ 4*σ^2) (hc : 0 ≤ E) (hp : 0 ≤ F)
    (he : E*F*σ^2 ≤ limitDensity I * fill I m) :
    4 * E * scaleCost I * ((if d₁ = 2 then T else (δ₇:ℝ)+debit I T)*F) ≤ T₅ := by
  have hh := scaleCost_pos I
  have hs := scanTime_pos I
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.scanTime_cap ht) hp) (by positivity : 0 ≤ 4*E*scaleCost I)).trans ?_
  rw [← density_eq]
  have h₀ := mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ 4*scaleCost I*scanTime I)
  linarith only [h₀]

end AH.Census.Group.Heat.Motion
