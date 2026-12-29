module

public import Pairing.MeshAccess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint control of all exceptional physical contacts without an additive error -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Filter Topology

variable {n m l k : ℕ}

variable {X I : Type} [AddCommGroup X] [Fintype I] {δ : I → X} (g : Grid δ (side l))


variable [Fintype X] {t U μ β b : ℝ} {i : I}
local notation "Z₀" => Z δ t U μ β

def shadow (t U μ β b : ℝ) (i : I) (m k : ℕ) (R : Record X (side n)) :=
  if Observed g t U μ β b i m k R then markers g t U μ β b i m k R else univ

theorem visible {R : Record X (side n)} {v : Label m X}
    (hv : ¬hidden g (shadow g t U μ β b i m k R) v) :
    Observed g t U μ β b i m k R ∧ ¬hidden g (markers g t U μ β b i m k R) v := by
  unfold shadow at hv
  split at hv
  · exact ⟨‹_›,hv⟩
  exact False.elim (hv ⟨(v,v),mem_univ _,by rw [length_zero]; omega⟩)

variable (i)

theorem shadow_law (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 128*(side m:ℝ)*Real.log b ≤ β*U) :
    ∀ᶠ N in atTop, ∀ (n k j : ℕ), N = side n → side n = j+j → side n = side m*k → 0 < k →
      Cloud (shadow (n := n) g t U μ β b i m k) (probMass δ t U μ β i)
        (4*Z₀) (fun p => toll b (span (length g) p)) := by
  have hz := Z_pos δ t U μ β
  have hb' : 0 < b := by linarith
  have he (P : Finset (Bond m X)) := observation_law g hd i m ht hU hμ hβ hb'
    (ε := Z₀ * ∏ p ∈ P, toll b (span (length g) p))
    (mul_pos hz (prod_pos (fun _ _ => by unfold toll; positivity)))
  filter_upwards [torus_packing g i hs hd ht hU hμ hβ hb hc ha,Filter.eventually_all.mpr he]
    with N h hh n k j hn hj hk hk'
  refine ⟨fun _ => prob_nn ..,fun _ => by unfold toll; positivity,fun P => ?_⟩
  have ha' := add_le_add (h n k j hn hj hk hk' P) (hh P n k hn)
  apply le_trans _ (ha'.trans_eq (by ring))
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  have hp := prob_nn δ t U μ β i R
  by_cases hR : Observed g t U μ β b i m k R
  · simp [shadow,hR]
  rw [ite_eq_left hR]
  split <;> split <;> linarith only [hp]

theorem shadow_length (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 128*(side m:ℝ)*Real.log b ≤ β*U) :
    ∀ᶠ N in atTop, ∀ (n k j : ℕ), N = side n → side n = j+j → side n = side m*k → 0 < k →
      ∀ (T : Finset (Label m X)) (r : ℕ) (E : Finset (Record X (side n))),
      (∀ R ∈ E, r ≤ ∑ p ∈ shadow g t U μ β b i m k R, breadth (length g) T p) →
      (∑ R ∈ E, probMass δ t U μ β i R) ≤
        4 * Z₀ * Real.exp (T.card * (65536/b^5)) / b^r := by
  have hz := Z_pos δ t U μ β
  have hb' : 1 ≤ b := by linarith
  filter_upwards [shadow_law g i hs hd ht hU hμ hβ hb hc ha]
    with N h n k j hn hj he hk T r E hE
  exact ((h n k j hn hj he hk).tail hb' (breadth (length g) T) E r hE).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (breadth_sum hb (length_sum g hd) T))
      (by positivity)) (by positivity))

end AH.Sweep.Beacon
