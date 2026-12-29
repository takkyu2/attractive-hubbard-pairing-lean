module

public import Pairing.EdgeMeasure
public import Pairing.CoveredLength
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Access on all exterior subsets, including probes with one arbitrary endpoint -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} {n m l k : ℕ} {R : Record X (side n)}
  (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i R
local notation "b₀" => (dt (side n) * (β*t))
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))
local notation "m₀" => (width X I+1 : ℕ)
local notation "π₀" => probMass δ t U μ β i
local notation "Λ" => lines δ t U μ β R

def Observed (t U μ β b : ℝ) (i : I) (m k : ℕ) (R : Record X (side n)) :=
  (spacetime δ t U μ β i R).det ≠ 0 ∧
  ∀ (x y : Label m X),
    (¬hidden g (markers g t U μ β b i m k R) x ∨ ¬hidden g (markers g t U μ β b i m k R) y) →
    ∀ f h : Index X I → X, (f = head δ ∨ f = tail δ) → (h = head δ ∨ h = tail δ) →
    tension (edgeMeasure f t β k R y) (edgeMeasure h t β k R x)
      ((spacetime δ t U μ β i R)⁻¹.map abs) ≤ expense t β b m * rate b (length g x y)

theorem observation_law (hd : Fintype.card I ≤ 3) (i : I) (m : ℕ)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 0 < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n k : ℕ), N = side n →
      (∑ R ∈ univ.filter (fun R : Record X (side n) =>
        ¬Observed g t U μ β b i m k R), probMass δ t U μ β i R) ≤ ε := by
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
    fun x y => gate_pair g hd ht hμ hβ hq hb hr hh.2.1 x y (hd' (x,y))⟩

variable {g}
variable {Ω κ : Type} [Fintype Ω] [Fintype κ]
  {e : Ω → Label m X} {v w : κ → Point X I (side n)}

def leftAt (δ : I → X) (t β : ℝ) (k : ℕ) (R : Record X (side n))
    (v : κ → Point X I (side n)) (e : Ω → Label m X) :=
  Matrix.of fun j z => edgeMeasure (tail δ) t β k R (e z) (v j)

def rightAt (δ : I → X) (t β : ℝ) (k : ℕ) (R : Record X (side n))
    (w : κ → Point X I (side n)) (e : Ω → Label m X) :=
  Matrix.of fun z j => edgeMeasure (head δ) t β k R (e z) (w j)

local notation "W₀" => Matrix.submatrix (envelope (length g) b) e e

theorem Observed.access (h : Observed g t U μ β b i m k R) (ht : 0 < t) (hβ : 0 < β)
    (hd : Fintype.card I ≤ 3) (hb : 1 ≤ b) (he : Function.Injective e)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (hH : ∀ z, ¬hidden g (markers g t U μ β b i m k R) (e z)) :
    Profile W₀ 131072 ∧
    Access W₀ (leftAt δ t β k R v e) (rightAt δ t β k R w e)
      ((M₀⁻¹.map abs).submatrix w v) (expense t β b m) := by
  refine ⟨(torus_profile g hd hb).part he,?_⟩
  exact access_restrict (l := fun z => edgeMeasure (tail δ) t β k R (e z))
    (r := fun z => edgeMeasure (head δ) t β k R (e z)) hv hw
    (fun z => (edgeMeasure_contact ht hβ _ _).nn) (fun z => (edgeMeasure_contact ht hβ _ _).nn)
    (Controls.reflect (fun _ _ => abs_nonneg _)) (by unfold expense; positivity)
    (fun x y => h.2 (e x) (e y) (.inl (hH x)) _ _ (.inr rfl) (.inl rfl))

end AH.Sweep.Beacon
