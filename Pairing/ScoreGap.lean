module

public import Pairing.ScoreClock
public import Pairing.SightLaw
public import Pairing.PinEdit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A prescribed layer fails the time-separation requirement with small probability -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records GibbsTrace Panel Census.Group Filter Topology Spectral

open Wick
variable {m n l d r N A w : ℕ} {t U β H b ε : ℝ}
local notation "Y" => dilate t U

open QXY.Ray

def clockBad {X : Type} {n m : ℕ} (l k : ℕ) (B : Finset (Coord m)) (T : Record X (side n)) :=
  ∃ y ∈ B, ¬Spaced k (clockWidth l) y T

theorem clockBad_iff {X : Type} {T T' : Record X (side n)} (hp : sameClock T T')
    (l k : ℕ) (B : Finset (Coord m)) :
    clockBad l k B T ↔ clockBad l k B T' := by
  simp only [clockBad,Spaced,cramped,ne_eq,hp.empty]

def SmallGaps (l A : ℕ) (t U ε : ℝ) :=
  ∀ (X I : Type) [Fintype X] [Fintype I] [AddCommGroup X] (δ : I → X) (_ : Grid δ (side l))
    (i : I) (β μ : ℝ) (m : ℕ), Fintype.card I ≤ 3 → 0 < β →
    β*scale t U/(side m:ℝ) ≤ dilate t U →
    ∀ᶠ N in atTop, ∀ n j k, N = side n → side n = j+j → side n = side m*k →
      0 < k → ∃ hz : 0 < (samples δ t U μ β i (side n)).total, ∀ B : Finset (Coord m),
        B.card ≤ A → (samples δ t U μ β i (side n)).law hz
          (fun T => bit (clockBad l k B T)) ≤ ε

theorem gaps_small (ht : 0 < t) (hU : 0 < U) (he : 0 < ε) (A : ℕ) :
    ∀ᶠ l in atTop, SmallGaps l A t U ε := by
  have hy : 0 < Y := Real.exp_pos _
  filter_upwards [gap_budget_small he A (capIntensity Y)] with l hl
  intro X I iX iI iA δ g i β μ m hd hβ hc
  have hw := zero_lt_one.trans_le (clockWidth_one l)
  have hi := intensity_cap ht hU hβ hc (cubic_size g hd)
  have hz := Z_pos δ t U μ β
  have hm : 0 < (side m:ℝ) := by unfold side; positivity
  filter_upwards [spaced_law δ t μ i hU hβ hw m,eventually_mass δ t μ i hU hβ]
    with N hgap hem n j k hn hj hk hk'
  subst N
  have hpos := (half_pos hz).trans_le hem.1
  refine ⟨hpos,fun B hb => ?_⟩
  have h := (hgap n j k rfl hj hk hk' B).trans (gap_estimate
    (by unfold intensity; positivity) (by unfold capIntensity; positivity) hz hi hl hb)
  rw [← mul_le_mul_iff_right₀ hpos,Cubic.Mass.full,mul_comm _ ε]
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left hem.1 he.le))
  change (∑ T, probMass δ t U μ β i T * bit (clockBad l k B T)) ≤ _
  unfold chance
  refine sum_le_sum fun T _ => ?_
  change probMass δ t U μ β i T * bit (clockBad l k B T) ≤
    if clockBad l k B T then probMass δ t U μ β i T else 0
  by_cases hT : clockBad l k B T <;> simp [bit,hT]

end AH.Sweep.Beacon
