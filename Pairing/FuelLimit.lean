module

public import Pairing.FuelRegion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Passing from every sufficiently large bridge window to every sufficiently small positive chemical parameter -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology Excess Sweep.Panel

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ q D H η E F G ε t T : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "α₀" => floorMass I
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}

variable {w : ℕ} [NeZero w] {R ν Δ x y y' a a' b c : ℝ}

variable {K v : ℝ}
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "a₄" => ((w₄:ℕ):ℝ)

theorem beyond_cell (hk : 10^25 ≤ K) (b : ℝ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ →
    Swarm.Small K ν ∧ b ≤ ((4*(4*cell K ν):ℕ):ℝ) := by
  have hk' : 0 < K := by linarith only [hk]
  refine ⟨min (1/1000000) (min ((1/10^12)/(K+1)^2) (1/(1+b^2))),by positivity,?_⟩
  intro y hy hy'
  have ht := hy'.trans (min_le_right ..)
  have hc := (le_div_iff₀ (by positivity : 0 < (K+1)^2)).mp (ht.trans (min_le_left ..))
  have h : Swarm.Small K y :=
    ⟨hk,hy,hy'.trans (min_le_left ..),by rw [mul_comm]; exact hc⟩
  refine ⟨h,?_⟩
  have hb := (le_div_iff₀ (by positivity : 0 < 1+b^2)).mp (ht.trans (min_le_right ..))
  have hu : b^2 ≤ (cell K y:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hy
    linarith only [hb,hy,h.radius]
  have hl := le_of_sq_le_sq hu (Nat.cast_nonneg _)
  push_cast
  linarith only [hl,Nat.cast_nonneg (α := ℝ) (cell K y)]

theorem physical_windows {P : ℕ → ℝ → Prop}
    (hk : 10^25 ≤ K) (hv : 0 < v)
    (h : ∀ᶠ m : ℕ in atTop, ∀ σ, zone m σ → P m σ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ →
      ∃ m, Coupled K ν v m ∧ P m (v*((4*(4*cell K ν):ℕ):ℝ)) := by
  have hh : ∀ᶠ j : ℕ in atTop, ∀ y, zone j y →
      2 ≤ (j:ℝ) ∧ |Real.log (16*v)| ≤ j ∧ P j y := by
    filter_upwards [nat_event 2,nat_event |Real.log (16*v)|,h] with j hj he hf
    exact fun y hy => ⟨hj,he,hf y hy⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp (by_zone hh)
  obtain ⟨ν₀,h₀,hν⟩ := beyond_cell hk (b/v)
  refine ⟨ν₀,h₀,?_⟩
  intro y hy hy'
  obtain ⟨h₁,h₂⟩ := hν y hy hy'
  rw [div_le_iff₀ hv,mul_comm _ v] at h₂
  obtain ⟨j,hj,he,hf,hg⟩ := hb _ h₂
  exact ⟨j,⟨h₁,hv,he,hf,hj⟩,hg⟩

theorem physical_ready (hd : d₁ = 2 ∨ d₁ = 3) (hk : 10^25 ≤ K)
    (hv : 0 < v) (hD : 0 ≤ D) (hH : leak I H ≤ α₀/8) (hε : 0 < ε)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (k : ℕ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ →
      ∃ m, Coupled K ν v m ∧
        Roomy I k m (v*((4*(4*cell K ν):ℕ):ℝ)) D H ε c ∧ Scanning I m x := by
  apply physical_windows (P := fun j y => Roomy I k j y D H ε c ∧ Scanning I j x) hk hv
  filter_upwards [roomy_zone hd hD hH hε hc k,scanning_event I hx] with j hj he
  exact fun y hy => ⟨hj y hy,he⟩

end AH.Census.Group.Heat.Motion
