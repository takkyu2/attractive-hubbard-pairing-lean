module

public import Pairing.MeterTorus
public import Pairing.MeterRank
public import Pairing.LensRead
public import Pairing.MeterRare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Every changed-name witness to a failed kernel test incurs the electron impact cost -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "M₀" => spacetime δ t U μ β i T
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}

variable {Y : ℝ}

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "W₀" => envelope d b
local notation "th" => (h = head δ ∨ h = tail δ)

variable {J D K R M : ℕ} [NeZero J] {C Name₀ V : Type} [Fintype C]
  {ρ : C → C → ℕ} {loc : Label m X → C} {Z : Finset (Label m X)}
  {u₀ : Name₀ → C} {I₀ I₁ : Name₀ → V} {a₀ : Name₀} {w : C} {j : Bond m X → Fin J}

theorem Gallery.impact
    (G : Gallery δ t β b Y k d T M₀ A' u v u' v' χ S)
    (ht : sameClock T T') (hd : ∀ a b, d a b ≤ length g a b) (hρ : Veil.Measure ρ)
    (hw : ∀ y, ∑ z, W₀ z y ≤ 768) (hl : ∀ a b, ρ (loc a) (loc b) ≤ d a b)
    (hh : ∀ z ∈ zoneOf m k S u v, ∃ a, I₀ a ≠ I₁ a ∧ ρ (loc z) (u₀ a) ≤ D)
    (ha : ∀ a, ρ (loc x) (u₀ a) < ρ (loc x) (u₀ a₀) → I₀ a = I₁ a)
    (hk : 2*D+8 ≤ K) (hq : 0 ≤ q) (hu : q ≤ 1) (hs : 1/b ≤ q^(M+4))
    (hz : x ∈ Z) (hx : ρ (u₀ a₀) w ≤ M) (hr : ρ (loc x) (u₀ a₀) + M < R)
    (hf : Veil.Lens.flip (Veil.Gate.tick (j (x,y))) (readLevel δ t U μ β b Y i k d T (x,y))
      (levelAt δ t β b Y k d T' A' (x,y))) :
    w ∈ Veil.Lens.impact ρ (length g) loc Z (K+M) R q
      (readLevel δ t U μ β b Y i k d) (T,j) := by
  have hb (z) (hn : z ∈ zoneOf m k S u v) : ρ (loc x) (u₀ a₀) ≤ d x z + D := by
    obtain ⟨a,hg,hm⟩ := hh z hn
    have ht' := le_of_not_gt (fun h => hg (ha a h))
    exact ht'.trans ((hρ.tri (loc x) (loc z) (u₀ a)).trans (Nat.add_le_add (hl _ _) hm))
  have hΔ := G.rank_change ht x y hw hb hk (hd x y) hq hu hs
  exact Veil.Lens.affected (r := (x,y)) hρ (geometry g) hz hx (by omega) hr hf hΔ.1 hΔ.2

end AH.Sweep.Beacon
