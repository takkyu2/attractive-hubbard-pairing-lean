module

public import Pairing.FieldTimes

/-! # All large clocks admit the physical density bound uniformly in the position of the faces -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open GibbsTrace Records Wick Wick.Clock Panel Spectral Filter Topology

variable {n k m a b r : ℕ} {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {x y : Fin k → X} {θ : ℝ} {z₁ z₂ : Fin k → Fin n}

variable {w L : ℕ} {ρ D r₀ ε : ℝ} {g : Grid δ L} {p : Fin k → X → ℝ}

def fundedLaw (δ : I → X) (t U μ β : ℝ) (i : I) (p : Fin k → X → ℝ) (r₀ ε θ : ℝ) (n : ℕ) :=
  ∀ {a : ℕ} {z₁ z₂ : Fin k → Fin n},
    a ≤ long k 0 θ n → faceSlots a (short θ n) z₁ z₂ →
    ∀ (B : ℝ) (F : (Fin k → X) → (Fin k → X) → ℝ),
      0 ≤ B → (∀ x y, F x y ≤ B * Supply.law p x * Supply.law p y) →
      ∑ x, ∑ y, F x y * funded δ t U μ β i z₁ z₂ x y ≤
        B * (Z δ t U μ β * (2*r₀^k) + ε)

theorem paid_slots (i : I)
    (h : θ ∈ Set.Icc (0:ℝ) (1/4))
    (hU : 0 ≤ U) (hβ : 0 ≤ β) (hl : Supply.Estimate g w ρ t U μ β)
    (hD : 0 ≤ D) (hr : 0 < r₀) (he : 10^11*D*ρ ≤ r₀)
    (hp : ∀ i x, 0 ≤ p i x) (hm : ∀ i, ∑ x, p i x ≤ 1)
    (h₁ : ∀ z, 2^Fintype.card I * (2*D*Supply.reach p z) ≤ r₀)
    (h₂ : ∀ z x, Swarm.Covers g w z x → Supply.reach p x ≤ D*Supply.reach p z)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, fundedLaw δ t U μ β i p r₀ ε θ n := by
  have hb : Bound (ordered (blank (X := X))) 1 := by
    rw [ordered,List.ofFn_zero,List.prod_nil]
    exact unit_bound _
  filter_upwards [joint_price i h (zero_holds X) hb hU hβ hl hD hr he hp hm h₁ h₂ hε,
    eventually_ge_atTop (4*k+2*0)] with n hj hn
  intro a z₁ z₂ ha hz B F hB hF
  simp_rw [actual_price h hn ha hz]
  exact hj _ _ hB hF

end AH.Sweep
