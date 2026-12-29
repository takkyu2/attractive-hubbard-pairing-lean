module

public import Pairing.SightProbe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All pairs that pass their own test yield a probe estimate outside a negligible event -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {R R' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}

def Measured (t U μ β b : ℝ) (i : I) (m k : ℕ) (R : Record X (side n)) :=
  (spacetime δ t U μ β i R).det ≠ 0 ∧
  ∀ (x y : Label m X),
    (x,y) ∉ failed g t U μ β b i m k R →
    ∀ f h : Index X I → X, (f = head δ ∨ f = tail δ) → (h = head δ ∨ h = tail δ) →
    tension (edgeMeasure f t β k R y) (edgeMeasure h t β k R x)
      ((spacetime δ t U μ β i R)⁻¹.map abs) ≤ expense t β b m * rate b (length g x y)

theorem measured_law (hd : Fintype.card I ≤ 3) (i : I) (m : ℕ)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 0 < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n k : ℕ), N = side n →
      (∑ R ∈ univ.filter (fun R : Record X (side n) =>
        ¬Measured g t U μ β b i m k R), probMass δ t U μ β i R) ≤ ε := by
  obtain ⟨q,hq,hq'⟩ := thin δ t μ i hU hβ hε
  let c := (β*t)^2*(readingDrift X I β t q + coincide X I β t q)
  have h (z : Label m X × Label m X) : ∀ᶠ N : ℕ in atTop,
      dt N * c ≤ rate b (length g z.1 z.2) := by
    have hp := rate_pos hb (length g z.1 z.2)
    filter_upwards [Wire.eventual_small (c / rate b (length g z.1 z.2))] with N hN
    rwa [← mul_div_assoc,div_le_one hp] at hN
  filter_upwards [hq',mesh_clear X I β t q,Filter.eventually_all.mpr h] with N hN hh hd' n k hn
  subst N
  refine le_trans ?_ hN
  rw [thinMass,← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prob_nn ..)
  intro R hR
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! hr
  exact (mem_filter.mp hR).2 ⟨abs_pos.mp (hq.trans_le hr),
    fun x y => partial_probe g hd ht hμ hβ hq hb hr hh.2.1 x y (hd' (x,y))⟩

end AH.Sweep.Beacon
