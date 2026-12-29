module

public import Pairing.BoundaryTally
public import Pairing.ThinRecords
public import Pairing.PinnedSample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! # Burden of every tiled submatrix supported in one spacetime box -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open GibbsTrace Wire Records
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {N n : ℕ} {R : Record X N}
  {S W : Finset (Fin N)} {P Q : Finset (Index X I)}
  {f g : Index X I → X} {a : ℝ}
local notation "Z₀" => Z δ t U μ β
local notation "π₀" => probMass δ t U μ β i

open Panel Wick.Patch Wick.Clock Wick.Clock.ArrayCore
variable {V : Finset X} {M : ℕ} {q H : ℝ}
local notation "𝒫" => gates V (head δ)
local notation "𝒬" => gates V (tail δ)
local notation "D₀" => (M * degree (Fintype.card I))

local notation "M₀" => spacetime δ t U μ β i R
local notation "T₀" => tally δ t U μ β i a V S
local notation "Λ" => lines δ t U μ β R
local notation "b₀" => (dt N * (β*t))
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))
local notation "m₀" => (width X I+1 : ℕ)

def Clear (δ : I → X) (t U μ β : ℝ) (i : I) (S : Finset (Fin N)) (V : Finset X)
    (B : ℝ) (R : Record X N) :=
  (spacetime δ t U μ β i R).det ≠ 0 ∧
  ∀ {σ : Type} [Fintype σ] (A : σ → Placed (Depth N (width X I)) X),
    let L := lines δ t U μ β R
    Tiled (finePins I R) L A → Footprint I R A S V →
    burden (spacetime δ t U μ β i R) (origin L A) (position L A) ≤ B

def budget (d M : ℕ) (a β t H : ℝ) := (M * degree d)^2 * ((β*t/a)^2 * H + 1)

theorem clear_of (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hq : 0 < q) (hr : q ≤ |(M₀).det|) (hb : 4*(m₀:ℝ)*b₀ ≤ 1) (ha : 0 < a)
    (hN : 0 < N) (hv : V.card ≤ M)
    (he : dt N * C₀ ≤ 1) (hH : 0 ≤ H) (hl : T₀ R ≤ H) :
    Clear δ t U μ β i S V (budget (Fintype.card I) M a β t H) R := by
  refine ⟨abs_pos.mp (hq.trans_le hr),?_⟩
  intro σ _ A L hh hs
  obtain ⟨h₁,h₂⟩ := contacts (i := i) hh hs ht hβ hμ
  have hu := double_rectangle ht hβ hμ hq hr hb ha hN h₁ h₂ (tally_controls hl)
  refine hu.trans ?_
  have hp := gate_degree δ _ (.inl rfl) hv
  have hs' := gate_degree δ _ (.inr rfl) hv
  have hd : 0 ≤ D₀ := by unfold degree; positivity
  rw [budget,sq D₀,mul_assoc D₀ D₀]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl he) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_
  gcongr

theorem mesh_clear (X I : Type) [Fintype X] [Fintype I] (β t q : ℝ) :
    ∀ᶠ N in atTop, 0 < N ∧ 4*((width X I + 1 : ℕ):ℝ)*(dt N*(β*t)) ≤ 1 ∧
      dt N * ((β*t)^2*(readingDrift X I β t q + coincide X I β t q)) ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0:ℕ), Wire.eventual_small
    (4*((width X I+1:ℕ):ℝ)*(β*t)),Wire.eventual_small
    ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))] with N hN h₁ h₂
  rw [mul_left_comm] at h₁
  exact ⟨hN,h₁,h₂⟩

end AH.Sweep
