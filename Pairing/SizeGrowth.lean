module

public import Pairing.SizeMesh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential windows covering every sufficiently large diffusion scale -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}

def zone (m : ℕ) (σ : ℝ) := Real.exp (4*m) ≤ σ ∧ σ ≤ Real.exp (5*m)

theorem zone.big (h : zone m σ) : 1 ≤ σ :=
  (Real.one_le_exp (by positivity)).trans h.1

theorem zone.positive (h : zone m σ) : 0 < σ :=
  zero_lt_one.trans_le h.big

theorem by_zone {P : ℕ → ℝ → Prop}
    (h : ∀ᶠ m in atTop, ∀ σ : ℝ, zone m σ → P m σ) :
    ∀ᶠ σ : ℝ in atTop, ∃ m, zone m σ ∧ P m σ := by
  obtain ⟨m₀,hm⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (Real.exp (4*((m₀:ℝ)+5)))] with σ hσ
  have hs : 0 < σ := lt_of_lt_of_le (Real.exp_pos _) hσ
  rw [← Real.le_log_iff_exp_le hs] at hσ
  let m := ⌊Real.log σ/4⌋₊
  have hl : (m:ℝ) ≤ Real.log σ/4 := Nat.floor_le (by linarith)
  have hu : Real.log σ/4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have he : m₀ ≤ m := by exact_mod_cast (show (m₀:ℝ) ≤ m by linarith)
  have hz : zone m σ := by
    rw [zone,← Real.le_log_iff_exp_le hs,← Real.log_le_iff_le_exp hs]
    constructor <;> linarith
  exact ⟨m,hz,hm _ he σ hz⟩

theorem pow_event (c : ℝ) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, c*(m:ℝ)^n ≤ Real.exp (m:ℝ) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul c).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with m hm
  change c*((m:ℝ)^n*Real.exp (-(m:ℝ))) ≤ 1 at hm
  rwa [Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at hm

theorem nat_event (c : ℝ) : ∀ᶠ m : ℕ in atTop, c ≤ (m:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)

theorem exp_event (c : ℝ) : ∀ᶠ m : ℕ in atTop, c ≤ Real.exp (m:ℝ) := by
  simpa using pow_event c 0

end AH.Census.Group.Heat.Motion
