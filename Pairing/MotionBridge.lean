module

public import Pairing.MotionNear
public import Pairing.HeatWindows
public import Pairing.HeatMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # An ordinary finite-clock bridge with a uniform diffusive lower bound -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

local notation "d₁" => Fintype.card I
variable {n : ℕ} {D : ℝ} {a b : X}

omit [Fintype I] in
theorem nearest_site (y : X) : ∃ v : I → ℤ, project g v = y ∧
    ∀ i, |(v i:ℝ)| = Spectral.dist (g.lay.symm y i) := by
  choose v hv hd using fun i => nearest (g.lay.symm y i)
  refine ⟨v,?_,?_⟩
  · rw [project,funext hv,g.lay.apply_symm_apply]
  intro i
  have h := hd i
  have e : |v i| = (Spectral.dist (g.lay.symm y i) : ℤ) := by
    rcases le_total 0 (v i) with h'|h'
    · rw [abs_of_nonneg h']; omega
    rw [abs_of_nonpos h']; omega
  rw [← Int.cast_abs,e,Int.cast_natCast]

omit [Fintype I] in
theorem zero_drift : drift (0 : I → ℝ) = fun _ => 1 := by
  funext j
  simp [drift,AH.offset]

theorem kernel_low (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 1 ≤ σ) (hL : σ ≤ L) (ht : 2*σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2)
    (hD : D ≤ slowness I * σ) (hm : mesh I u ≤ floorMass I/(4*σ^d₁))
    (y : X) (hy : (Spectral.width (g.lay.symm y) : ℝ) ≤ D*σ) :
    nearMass I D/σ^d₁ ≤ kernel δ u (0 : I → ℝ) y := by
  obtain ⟨v,hv,hd⟩ := nearest_site g y
  have he (i) : |(v i:ℝ)| ≤ D*σ := (hd i).le.trans
    ((Nat.cast_le.mpr (le_sup (f := fun i => Spectral.dist (g.lay.symm y i)) (mem_univ i))).trans hy)
  have hk (i) : |(v i:ℝ)| ≤ slowness I * σ^2 :=
    (he i).trans ((mul_le_mul_of_nonneg_right hD (zero_le_one.trans hs)).trans_eq (by ring))
  have h := near_mean g (p := (0 : I → ℝ)) (D := D) hu hl hs hL ht ht' hk hm
    (fun _ => by simp) (fun i => by simpa using he i)
  simp only [hv,zero_drift,massAt,plain] at h
  exact h

theorem bridge_kernel (δ : I → X) (F : B → Bin n) (τ : ℝ) (a b : X) :
    bridgeWord F δ τ a b (fun _ => 1) = kernel δ (Heat.ticks F τ) (0 : I → ℝ) (b-a) := by
  apply sum_congr rfl
  intro w _
  rw [show afterAll δ a w = a + dest δ w by rfl,word_as_run,eq_sub_iff_add_eq,
    add_comm (dest δ w),ite_mul,one_mul,zero_mul]

theorem bridge_low (F : B → Bin n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hl : ∀ b, 2*d₀*Heat.ticks F τ b ≤ 1) (hs : 1 ≤ σ) (hL : σ ≤ L)
    (ht : 2*σ^2 ≤ ∑ b, Heat.ticks F τ b) (ht' : (∑ b, Heat.ticks F τ b) ≤ 4*σ^2)
    (hD : D ≤ slowness I * σ)
    (hm : mesh I (Heat.ticks F τ) ≤ floorMass I/(4*σ^d₁))
    (hy : (Spectral.width (g.lay.symm (b-a)) : ℝ) ≤ D*σ) :
    nearMass I D/σ^d₁ ≤ bridgeWord F δ τ a b (fun _ => 1) := by
  rw [bridge_kernel]
  exact kernel_low g (fun _ => by unfold Heat.ticks duration dt; positivity) hl hs hL ht ht' hD hm _ hy

end AH.Census.Group.Heat.Motion
