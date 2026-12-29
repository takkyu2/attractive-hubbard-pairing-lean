module

public import Pairing.ClockBackground
public import Pairing.CutSchedule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Independent prices for the fields of an arbitrary finite string -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock Wire Filter Topology


variable {ι : Type} [Fintype ι] [DecidableEq ι] {N m : ℕ} {z : ℝ}

theorem priced_ordered {A : Fin N → SqR ι} {p : Fin N → ℝ}
    (hn : N = m+m) (hm : 0 < m) (hp : ∀ j, 0 ≤ p j)
    (h : ∀ j, Priced m z (p j) (A j)) :
    (ordered A).trace ≤ z * ∏ j, p j := by
  subst N
  choose B he hb using h
  have hh : (ordered B).trace ≤ z := by
    have hu : ordered B ∈ Board.words (univ.image B) (m+m) :=
      prod_word (fun j => mem_image_of_mem _ (mem_univ j))
    refine word_upper hm hu ?_
    intro b hh
    obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    exact hb j
  rw [funext he,ordered_smul,trace_smul,smul_eq_mul,mul_comm z]
  exact mul_le_mul_of_nonneg_left hh (prod_nonneg fun j _ => hp j)

theorem eventually_bound {A : ℕ → SqR ι} (h : Tendsto A atTop (𝓝 1)) :
    ∀ᶠ n in atTop, Bound (A n) 2 := by
  have h₁ (i j : ι) : Tendsto (fun n => |A n i j|) atTop (𝓝 |(1 : SqR ι) i j|) :=
    by
      have he : Continuous (fun P : SqR ι => P i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact ((he.tendsto _).comp h).abs
  have h₂ (i : ι) : ∀ᶠ n in atTop, ∑ j, |A n i j| ≤ 2 := by
    exact (tendsto_finsetSum univ (fun j _ => h₁ i j)).eventually
      (ge_mem_nhds (((unit_bound ι).1 i).trans_lt (show (1:ℝ) < 2 by norm_num)))
  have h₃ (j : ι) : ∀ᶠ n in atTop, ∑ i, |A n i j| ≤ 2 := by
    exact (tendsto_finsetSum univ (fun i _ => h₁ i j)).eventually
      (ge_mem_nhds (((unit_bound ι).2 j).trans_lt (show (1:ℝ) < 2 by norm_num)))
  exact (eventually_all.mpr h₂).and (eventually_all.mpr h₃)

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {k : ℕ} {δ : I → X} {t U μ β : ℝ} {i : I} {F : Fin N → Single X}
  {κ : Type} [Fintype κ] {x y : κ → X} {v w : κ → Fin N}
local notation "Z₀" => Z δ t U μ β
local notation "J₀" => jointStep δ t U μ β i (dt N)

theorem field_prices (δ : I → X) (t U μ β : ℝ) (i : I) :
    ∀ᶠ N in atTop, ∀ m : ℕ, N = m+m →
    Priced m (2*(Z δ t U μ β)) 1 (jointStep δ t U μ β i (dt N)) ∧
    ∀ C : Single X, Bound C 1 → Priced m (2*(Z δ t U μ β)) 4 (jointStep δ t U μ β i (dt N) * twin C) := by
  have h₁ := joint_deriv δ t U μ β i
  have h₂ := joint_zero δ t U μ β i
  have ht : Tendsto (fun n => jointStep δ t U μ β i (dt n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,h₂] using! (h₁.continuousAt.tendsto.comp dt_zero)
  have hz := Z_pos δ t U μ β
  have hs : ((-β) • H δ t U μ).IsSymm := (H_symm ..).smul _
  filter_upwards [Beacon.background h₁ h₂ hs (Z := 2*(Z δ t U μ β))
    (by change (Z δ t U μ β) < _; linarith only [hz]),eventually_bound ht,
    Census.rare (Fock X) (show 0 < 2*(Z δ t U μ β) by positivity) (show (1:ℝ) < 2 by norm_num)]
    with N hb hn hr m hm
  refine ⟨hb m hm,?_⟩
  intro C hc
  rw [show (4:ℝ) = 2*2 by norm_num]
  apply hr m _ _ hm (by norm_num)
  simpa only [mul_one,twin] using! hn.mul (hc.tensor hc) (by norm_num) zero_le_one

end AH.Sweep
