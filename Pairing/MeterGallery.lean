module

public import Pairing.MeterLocated
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditions for interior replacement in the electronic tests -/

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
local notation "π₁" => (labelAt (n := n) (X := X) (I := I) m k)
local notation "E₀" => boosted t β Y m

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "W₀" => envelope d b
local notation "a₀" => (1/Y^1500)
local notation "A₀" => bankPrice a₀ (defectLimit t β m) 393216
local notation "th" => (h = head δ ∨ h = tail δ)

structure Gallery (δ : I → X) (t β b Y : ℝ) (k : ℕ) (d : Label m X → Label m X → ℕ)
    (T : Record X (side n)) (A A' : Board X I n) (u v : ι → Point X I (side n))
    (u' v' : τ → Point X I (side n)) (χ : Point X I (side n) → ℝ) (S : Finset (Label m X)) :
    Prop where
  grid : Geometry d
  major : Profile (envelope d b) 393216
  hd : Fintype.card I ≤ 3
  ht : 0 < t
  hβ : 0 < β
  hy : 1024 ≤ Y
  hb : 256 ≤ b
  lower : Y ≤ b^16
  mesh : side n = side m * k
  part : 0 < k
  spacing : β*t/(side m:ℝ) ≤ Y^101
  cover : Cover A A' u v u' v' χ
  regular : A.det ≠ 0
  old : (A.submatrix u v).det ≠ 0
  new : (A'.submatrix u' v').det ≠ 0
  binary : ∀ i, χ i = 0 ∨ χ i = 1
  front : Buffered A u v χ (labelAt m k) d
  back : Buffered A'ᵀ v' u' χ (labelAt m k) d
  localize : Abrupt A A' χ (labelAt m k) d
  before : Rapid (island A u v) (labelAt m k) d b Y
  after : Rapid (island A' u' v') (labelAt m k) d b Y
  charge : ∀ z, rowBill (wall A A' χ) (labelAt m k) z ≤ defectLimit t β m
  left : Tagged A u v (labelAt m k) (Subtype.val : S → Label m X)
    (fun z => edgeMeasure (tail δ) t β k T z.val)
  right : Tagged Aᵀ v u (labelAt m k) (Subtype.val : S → Label m X)
    (fun z => edgeMeasure (head δ) t β k T z.val)
  lit : ∀ z ∈ S, LitAt δ t β b Y k d T A z

variable (G : Gallery δ t β b Y k d T A A' u v u' v' χ S)
include G

theorem Gallery.pos :
    0 < b ∧ 0 < Y ∧ 0 < E₀ ∧ 0 ≤ β*t/(side m:ℝ) ∧ 0 ≤ defectLimit t β m := by
  have hh : 0 < Y := by linarith only [G.hy]
  have ht := G.ht
  have hβ := G.hβ
  exact ⟨by linarith only [G.hb],hh,boosted_pos t β hh m,by positivity,
    by unfold defectLimit; positivity⟩

theorem Gallery.bank : Bank A A' u v u' v' χ π₁ W₀ a₀ :=
  bank_bound G.grid G.hb G.hy G.lower G.front G.back G.localize G.before G.after

theorem Gallery.faces : Facing A A' u v u' v' π₁ W₀ A₀ := by
  obtain ⟨_,hy,_,_,hd⟩ := G.pos
  exact G.bank.facing G.cover G.old G.new G.major (by positivity) hd G.binary G.charge

end AH.Sweep.Beacon
