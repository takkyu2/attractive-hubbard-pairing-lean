module

public import Pairing.PilePay

/-! # Recoverable local edits on a common physical clock -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.ArrayCore Wick.Clock.Strands Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}

structure Bounds (δ : I → X) (t U μ β ν H b' : ℝ) (R : Finset (Coord n))
    (L h₀ a m k D : ℕ) : Prop where
  he : side n = side m*k
  hk : 0 < k
  hI : Fintype.card I ≤ 3
  hsim : Simple δ
  ht : 0 < t
  hβ : 0 < β
  hu : 0 < U
  hn : 0 ≤ ν
  hv : ν ≤ 1
  hμ : μ = chem (Fintype.card I) t U ν
  hy : 1024 ≤ dilate t U
  hbb : 256 ≤ b'
  hyb : b'^(D+8) ≤ dilate t U
  hw : 1 ≤ β*scale t U/(side m:ℝ)
  he₀ : β*scale t U/(side m:ℝ) ≤ dilate t U
  hd₀ : 300 ≤ a
  hgap : GapScales (dt (side n)*(β*U/2)) (dilate t U) L h₀
  hS : duration R (β*scale t U) ≤ H
  hm : ∀ T : Record X (side n), 0 ≤ Records.mass U β T
  hμ' : μ+U/2 ≤ 0

def onPins (I : Type) [Fintype I] (T : Record X (side n))
    (W Z : Point X I (side n) → Prop) :=
  ∀ z : Point X I (side n), ∀ p, finePins I T z.1 = some (z.2,p) → (W z ↔ Z z)

theorem onPins.toggle_eq {W Z : Point X I (side n) → Prop} (h : onPins I T W Z) :
    toggle W T = toggle Z T := by
  funext j
  cases he : T j with
  | none => simp [toggle,he]
  | some p =>
    obtain ⟨x,b⟩ := p
    have hm : finePins I T (pinSlot X I j) = some (x,b) := by rw [fine_slot,he]
    rw [toggle_at _ _ he,toggle_at _ _ he,h (pinSlot X I j,x) b hm]

def issued (δ : I → X) (t U μ β H : ℝ) (i : I) (T : Record X (side n))
    (G : Spectral.Grid δ (side w)) (M K L a k D : ℕ) (R : Finset (Coord n))
    (S B : Finset (Label m X)) (V : Finset X) {κ : Type} [Fintype κ]
    (f h : κ → Point X I (side n)) (W : Point X I (side n) → Prop) (p : ℝ) :=
  (occupiedSteps T).card ≤ L ∧
  ∃ (σ : Type) (_ : Fintype σ) (A : σ → Placed (Depth (side n) (width X I)) X)
    (E : Finset σ) (x y : κ → σ),
    Ticket δ t U μ β i T G M K L a k D R S B A E x y f h ∧
    (∀ j, (A j).lower.site ∈ V ∧ (A j).upper.site ∈ V) ∧
    onPins I T (marks A E y) W ∧
    (∏ j ∈ E, (pieces (lines δ t U μ β T) A j).volume^2) *
      Real.exp (toll δ t U μ β T A E +
        allowance (Fintype.card I) K M (Fintype.card κ) B.card H (dilate t U)
          (dt (side n)*(β*U/2))) ≤ p

end AH.Sweep.Panel.Collection
