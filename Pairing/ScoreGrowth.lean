module

public import Pairing.WindingLit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Eventual polynomial bounds for absolute errors in winding -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records GibbsTrace Panel Census.Group Filter Topology Spectral

def Moderate (f : ℕ → ℝ) := ∃ d : ℕ, ∀ᶠ l in atTop,
  0 ≤ f l ∧ f l ≤ (side l:ℝ)^d

namespace Moderate
variable {f g : ℕ → ℝ} {a : ℝ}

theorem const (ha : 0 ≤ a) : Moderate (fun _ => a) := by
  obtain ⟨n,hn⟩ := exists_nat_gt a
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop n] with l h
  rw [pow_one]
  exact ⟨ha, hn.le.trans (by exact_mod_cast h.trans (Nat.le_add_right l 4))⟩

theorem edge : Moderate (fun l => (side l:ℝ)) :=
  ⟨1,Eventually.of_forall fun l => ⟨by positivity, (pow_one _).symm.le⟩⟩

theorem mul (hf : Moderate f) (hg : Moderate g) : Moderate (fun l => f l * g l) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n,?_⟩
  filter_upwards [hm,hn] with l h₁ h₂
  rw [pow_add]
  exact ⟨mul_nonneg h₁.1 h₂.1,mul_le_mul h₁.2 h₂.2 h₂.1 (by positivity)⟩

theorem pow (hf : Moderate f) (k : ℕ) : Moderate (fun l => f l ^ k) := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m*k,?_⟩
  filter_upwards [hm] with l h
  rw [pow_mul]
  exact ⟨pow_nonneg h.1 k,pow_le_pow_left₀ h.1 h.2 k⟩

theorem add (hf : Moderate f) (hg : Moderate g) : Moderate (fun l => f l + g l) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨max m n + 1,?_⟩
  filter_upwards [hm,hn] with l h₁ h₂
  have h : 2 ≤ (side l:ℝ) := by unfold side; push_cast; linarith
  have h' : 1 ≤ (side l:ℝ) := by linarith
  refine ⟨add_nonneg h₁.1 h₂.1,(add_le_add
    (h₁.2.trans (pow_le_pow_right₀ h' (le_max_left m n)))
    (h₂.2.trans (pow_le_pow_right₀ h' (le_max_right m n)))).trans ?_⟩
  rw [← mul_two,pow_succ]
  gcongr

theorem half (hf : Moderate f) : Moderate (fun l => f l / 2) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (const (by norm_num))

theorem small (hf : Moderate f) (ha : 0 < a) :
    ∀ᶠ l in atTop, f l / saving l ≤ a := by
  obtain ⟨d,hd⟩ := hf
  have ht : Tendsto (fun l : ℕ => l / 2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (2*n)] with l h using by omega
  have h₀ := ((tendsto_pow_const_div_const_pow_of_one_lt d
    (by norm_num : (1:ℝ) < 2)).comp ht).const_mul (7^d)
  rw [mul_zero] at h₀
  filter_upwards [hd,eventually_ge_atTop 2,h₀.eventually (gt_mem_nhds ha)] with l hl h hh
  have he : (side l:ℝ) ≤ 7*((l/2:ℕ):ℝ) := by exact_mod_cast (show side l ≤ 7*(l/2) by unfold side; omega)
  have hs : saving l = (2:ℝ)^(l/2) := by
    unfold saving side
    congr 1
    omega
  rw [hs]
  refine le_trans (div_le_div_of_nonneg_right
    (hl.2.trans (pow_le_pow_left₀ (by positivity) he d)) (by positivity)) ?_
  rw [mul_pow,mul_div_assoc]
  exact le_of_lt hh

end Moderate

end AH.Sweep.Beacon
