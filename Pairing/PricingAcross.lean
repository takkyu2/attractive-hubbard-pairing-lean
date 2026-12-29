module

public import Pairing.PricingSamples

/-! # A single fine mesh for every choice of observation labels on a fixed torus -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Pricing
open Filter Topology Sweep Sweep.Panel Fibre Fibre.Lane Veil Spectral

variable {X I C : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Fintype C]
    {δ : I → X} {l n m B M K D J : ℕ} {i : I}
    {t U μ β H p q : ℝ} {d : C → C → ℕ} {g : Grid δ (side l)} [NeZero J]

def Across (g : Grid δ (side l)) (i : I) (t U μ β : ℝ) (ρ : C → C → ℕ)
    (m M K D J : ℕ) [NeZero J] (p q : ℝ) (n : ℕ) : Prop :=
  ∀ (F : Beacon.Label m X → C), (∀ x y, ρ (F x) (F y) ≤ Beacon.length g x y) →
  ∀ (S : Finset (Beacon.Label m X)), (∀ x, (S.filter fun i => F i = x).card ≤ M) →
  ∀ (p₀ : Bool → Beacon.Label m X) (k j : ℕ), side n = j+j → side n = side m*k → 0 < k →
    ∃ hz : 0 < (Beacon.samples δ t U μ β i (side n)).total,
      Rare (Veil.Gate.choose ((Beacon.samples δ t U μ β i (side n)).law hz) J (Beacon.Bond m X)) ρ
        (Lens.impact ρ (Beacon.length g) F S K D q
          (Beacon.readLevel δ t U μ β (root (dilate t U)) (dilate t U) i k
            (Veil.route (Beacon.length g) p₀))) p

theorem Screening.across (a : Screening B M K H p q (dilate t U))
    (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β)
    (hm : (side m:ℝ) ≤ H*(β*scale t U)) (h₄ : 1 ≤ q^D * J)
    (hd' : Measure d) (hg : Growth d B) :
    ∀ᶠ n in atTop, Across g i t U μ β d m M K D J p q n := by
  unfold Across
  refine eventually_all.mpr fun F => eventually_all.mpr fun hF =>
    eventually_all.mpr fun S => eventually_all.mpr fun hS => eventually_all.mpr fun p₀ => ?_
  exact a.sparse hs hd ht hU hμ hβ hm hd' hg hF hS h₄ p₀ i

end AH.Census.Group.Pricing
