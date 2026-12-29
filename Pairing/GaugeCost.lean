module

public import Pairing.MildGauge
public import Pairing.RampBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! # From endpoint pressures to a single-time electronic observable -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
namespace AH.Swarm
open GibbsTrace Spectral Effective Cell

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X) (t U ν β : ℝ)
local notation "d" => Fintype.card I
local notation "H₀" => H δ t U (chem d t U ν)
local notation "J" => scale t U

omit [AddCommGroup X] in
theorem field_diag (v : X → ℝ) : Effective.field v = diagonal (potential v) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp only [Effective.field,siteN,num_diag,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,
      diagonal_apply_eq,smul_eq_mul,Bool.false_eq_true,ite_false,ite_true,
      potential,AH.charge,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib]
  simp [Effective.field,siteN,num_diag,Matrix.sum_apply,e]

def changed (δ : I → X) (t U ν θ : ℝ) (v p : X → ℝ) :=
  deformed δ t U (ratio δ p) (onsite (Fintype.card I) ν θ v)

theorem difference (θ : ℝ) (v p : X → ℝ) :
    H₀ - changed δ t U ν θ v p = t • tiltCost δ p + (J*θ) • Effective.field v := by
  have hw : walk δ (ratio δ p) = walk δ (fun _ => 1) + tiltCost δ p := by
    rw [tiltCost,walk_add]
    simp only [add_sub_cancel]
    rfl
  have he : Effective.field (onsite d ν θ v) = Effective.field (fun _ : X => (4*d-ν)/2) - θ • Effective.field v := by
    simp only [Effective.field,onsite,sub_smul,mul_smul,sum_sub_distrib,Finset.smul_sum]
  rw [← deformed_one,changed,deformed,deformed,he,hw]
  module

variable {t U ν β} {n : ℕ} {θ r : ℝ}
local notation "N₀" => ((n:ℝ)+n)

def mgf (A : Op X) (β : ℝ) (v : X → ℝ) :=
  (TimeGauge.weight (potential v) * thermal A β).trace / total A β

theorem mgf_bound (hβ : 0 < β) (hn : 0 < n) (he : β*J*θ = N₀) (v : X → ℝ)
    (h : ∀ p ∈ ({0,v} : Finset (X → ℝ)), β * ev (changed δ t U ν θ v p) β
      (H₀ - changed δ t U ν θ v p) ≤ N₀*r) :
    mgf H₀ β v ≤ Real.exp r := by
  rw [mgf,div_le_iff₀ (total_pos (H_symm ..).eq β)]
  apply TimeGauge.estimate (H_symm ..) hβ hn
  intro D hD
  have hh : ∃ p ∈ ({0,v} : Finset (X → ℝ)), D = (-β) • H₀ + (β*t) • tiltCost δ p := by
    rcases mem_insert.mp hD with rfl|hD
    · exact ⟨0,mem_insert_self ..,by simp [tiltCost,walk,grad]⟩
    exact ⟨v,mem_insert_of_mem (mem_singleton_self _),
      (mem_singleton.mp hD).trans (symm_gauge ..)⟩
  obtain ⟨p,hp,rfl⟩ := hh
  refine ⟨_,deformed_symm δ t U (ratio δ p) (onsite d ν θ v)
    (by intro e; rw [ratio,ratio,grad_rev,Real.cosh_neg]),?_,h p hp⟩
  rw [← field_diag,← he]
  have eq : changed δ t U ν θ v p = H₀ - (t • tiltCost δ p + (J*θ) • Effective.field v) :=
    by rw [← difference δ t U ν θ v p,sub_sub_cancel]
  change _ = (-β) • changed δ t U ν θ v p
  rw [eq]
  module

end AH.Swarm
