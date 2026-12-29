module

public import Pairing.CrossCheck
public import Pairing.BeaconCost
public import Pairing.ThinRecords
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous large inverse entries at separated spacetime pairs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep.Beacon
open GibbsTrace Wick Records Wire Wire.Many Fiber

variable {X I Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {n k : ℕ}
  {a b : ℝ} {x : Ω → X} {d : Ω → Ω → ℕ}

variable [Fintype Ω]
local notation "Z₀" => Z δ t U μ β

theorem add_thin {N : ℕ} (E : Finset (Record X N)) (q : ℝ) :
    (∑ R ∈ E, probMass δ t U μ β i R) ≤
      (∑ R ∈ E.filter fun R => q ≤ |(spacetime δ t U μ β i R).det|, probMass δ t U μ β i R) +
        thinMass δ t U μ β i q N := by
  rw [← sum_filter_add_sum_filter_not E (fun R => q ≤ |(spacetime δ t U μ β i R).det|)]
  refine add_le_add le_rfl ?_
  simp only [thinMass,← sum_filter,not_le]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
    (fun _ _ _ => prob_nn ..)

variable [NeZero k]

set_option maxHeartbeats 600000 in
theorem crossing_law (i : I) (hs : Simple δ) (ht : 0 < t) (hU : 0 < U)
    (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 0 ≤ a)
    (x : Ω → X) (d : Ω → Ω → ℕ) :
    ∀ᶠ N in atTop, ∀ v w : Fin k → Ω, ∀ (n m : ℕ) (S : Ω → Finset (Fin (side n)))
      (E : Finset (Record X (side n))), N = side n → side n = m+m →
      Layout δ x d S a U β b → Apart d v w →
      (∀ R ∈ E, CrossCheck δ t U μ β i a b S x d v w R) →
      (∑ R ∈ E, probMass δ t U μ β i R) ≤ 3 * Z₀ * ∏ j, toll b (d (v j) (w j)) := by
  rw [eventually_all]
  intro v
  rw [eventually_all]
  intro w
  let f (j) := d (v j) (w j)
  let η := Z₀ * (∏ j, toll b (f j)) / 2
  let B := ∏ j, budget b (f j)
  have hz := Z_pos δ t U μ β
  have hb₁ : 1 ≤ b := by linarith
  have hp := zero_lt_one.trans_le hb₁
  have hB : 0 < B := prod_pos fun _ _ => budget_pos hp _
  have hη : 0 < η := by unfold η toll; positivity
  obtain ⟨q,hq,hq'⟩ := thin δ t μ i hU hβ hη
  filter_upwards [hq',overlapping i k hs ht hU hμ hβ (by positivity : 0 < b^16) hc
    ha hq (mul_pos hη hB)] with N h₁ h₂ n m S E hn hm g h₃ h₄
  subst N
  let E' := E.filter fun R => q ≤ |(spacetime δ t U μ β i R).det|
  have hh := h₂ n m _ _ _ _ E' (∏ j, fall b (f j)) (fun j => budget b (f j))
    rfl hm (g.diffuse ha v) (g.diffuse ha w) (by unfold fall; positivity)
    (g.viable hb₁ h₃.nearest) (fun _ h => (mem_filter.mp h).2)
    (fun _ h => reserve h₃ ha hb (h₄ _ (mem_filter.mp h).1))
  exact (add_thin E q).trans ((add_le_add (price_all hb f hz.le hh) h₁).trans_eq
    (by unfold η f; ring))

end AH.Sweep.Beacon
