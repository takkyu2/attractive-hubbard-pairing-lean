module

public import Pairing.BalDim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditions needed only for local ratios on a partially filled record -/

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
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}

variable {Y : ℝ}

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "Q₀" => (Matrix.map (A⁻¹) abs)
local notation "W₀" => envelope d b
local notation "a₀" => (1/Y^1500)
local notation "th" => (h = head δ ∨ h = tail δ)

local notation "Rt" => (fun z : S => edgeMeasure (head δ) t β k T (Subtype.val z))
local notation "fee" => (a₀ * defectLimit t β m * 393216)

structure Lookout (δ : I → X) (t β b Y : ℝ) (k : ℕ) (d : Label m X → Label m X → ℕ)
    (T : Record X (side n)) (A A' : Board X I n) (u v : ι → Point X I (side n))
    (u' v' : τ → Point X I (side n)) (χ : Point X I (side n) → ℝ) (S : Finset (Label m X)) :
    Prop where
  grid : Geometry d
  major : Profile (envelope d b) 393216
  ht : 0 < t
  hβ : 0 < β
  hy : 1024 ≤ Y
  hb : 1 ≤ b
  spacing : β*t/(side m:ℝ) ≤ Y^101
  cover : Cover A A' u v u' v' χ
  regular : A.det ≠ 0
  old : (A.submatrix u v).det ≠ 0
  new : (A'.submatrix u' v').det ≠ 0
  place : Located A A' u v u' v' χ (labelAt m k) (envelope d b) (1/Y^1500)
  charge : ∀ z, rowBill (wall A A' χ) (labelAt m k) z ≤ defectLimit t β m
  left : Tagged A u v (labelAt m k) (Subtype.val : S → Label m X)
    (fun z => edgeMeasure (tail δ) t β k T (Subtype.val z))
  right : Tagged Aᵀ v u (labelAt m k) (Subtype.val : S → Label m X)
    (fun z => edgeMeasure (head δ) t β k T (Subtype.val z))
  lit : ∀ z ∈ S, Readable δ t β b Y k d T A z

variable (G : Lookout δ t β b Y k d T A A' u v u' v' χ S)
include G

theorem Lookout.ready :
    0 < Y ∧ 0 ≤ defectLimit t β m ∧ 0 ≤ fee ∧ fee ≤ 1/Y^1300 := by
  have hy : 0 < Y := by linarith only [G.hy]
  have ht := G.ht
  have hβ := G.hβ
  have hb : 0 ≤ defectLimit t β m := by unfold defectLimit; positivity
  exact ⟨hy,hb,by positivity,
    (le_add_of_nonneg_left (by positivity : 0 ≤ 2*a₀)).trans
      (bank_charge G.hy (by positivity) G.spacing).2⟩

theorem Lookout.tensions (x : S) (y : Label m X) :
    tension (edgeMeasure (tail δ) t β k T y) (Rt x) Q₀ ≤ Y^411 * W₀ x y := by
  have ht := G.ht
  have hβ := G.hβ
  exact (G.lit _ x.property).pair (zero_lt_one.trans_le G.hb) G.hy (by positivity) G.spacing y

end AH.Sweep.Beacon
