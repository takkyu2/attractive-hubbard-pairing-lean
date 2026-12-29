module

public import Pairing.MotionOrder
public import Pairing.MotionPlain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform cost of a tube through all the bins of a labelled bridge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate


theorem controlled_bridges (I : Type) [Fintype I] :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ D : ℝ, ∃ c s : ℝ, 0 < c ∧ 1 ≤ s ∧ ∀ σ : ℝ, s ≤ σ →
    ∃ h : ℝ, 0 < h ∧
    ∀ (L : ℕ) [NeZero L] (X : Type) [AddCommGroup X] (δ : I → X) (g : Grid δ L)
      (B : Type) [Fintype B] (d : B → ℕ) (u : B → ℝ) (v : I → ℤ) (E : Word B I → Prop),
      Function.Injective d → 2*(H*σ) ≤ L → (∀ b, 0 ≤ u b) → (∀ b, u b ≤ h) →
      2*σ^2 ≤ ∑ b, u b → (∑ b, u b) ≤ 4*σ^2 →
      (∀ i, |(v i:ℝ)| ≤ D*σ) →
      restricted (drift (speed v (∑ b, u b))) u (fun w => E w ∧ dest δ w = project g v) ≤
        floorMass I/8/σ^Fintype.card I →
      c/σ^Fintype.card I ≤ restricted (fun _ => 1) u
        (fun w => (tube (cuts d) (speed v (∑ b, u b)) v u (H*σ) w ∧ ¬E w) ∧
          dest δ w = project g v) := by
  obtain ⟨H,hH,hH'⟩ := tube_width I
  refine ⟨H,hH,fun D => ⟨tubeMass I D,max 1 (D/slowness I),tube_pos I D,le_max_left ..,?_⟩⟩
  intro σ hs
  have hs₁ : 1 ≤ σ := (le_max_left ..).trans hs
  have hs' := zero_lt_one.trans_le hs₁
  have hD : D ≤ slowness I * σ := by
    rw [mul_comm]
    exact (div_le_iff₀ (slow_pos I)).mp ((le_max_right ..).trans hs)
  obtain ⟨h,hh,hm⟩ := choose_mesh I hs'
  refine ⟨min h (1/2),by positivity,?_⟩
  intro L _ X _ δ g B _ d u v E hd hL hu hu' ht ht' hv he
  have hL' : σ ≤ L := by
    linarith only [hL,hs',mul_le_mul_of_nonneg_right hH hs'.le]
  obtain ⟨hl,hb⟩ := hm B u hu (fun b => (le_min_iff.mp (hu' b)).1) ht'
  have hj := cuts_join (u := u) hd (lt_of_lt_of_le (by positivity) ht)
    (fun b => by linarith only [(le_min_iff.mp (hu' b)).2,ht,one_le_pow₀ hs₁ (n := 2)])
  exact ordinary_tube g hu hl hs₁ hL' ht ht' (cuts_ordered d) hj hD hv hb hH' hL he

end AH.Census.Group.Heat.Motion
