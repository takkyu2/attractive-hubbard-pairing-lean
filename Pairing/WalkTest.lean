module

public import Pairing.ProgramPrice
public import Pairing.OrderedBill

/-! # A test for a walk program and its fixed-endpoint erasure -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon Wick.Clock.ArrayCore

variable {n l' m' : ℕ} {X I J C B ι : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Fintype ι]

def clearing
    (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (S : Finset (Coord n)) (D : B → Bin n)
    (t U μ β η : ℝ) (K L h : ℕ) (i : I) (G : Spectral.Grid δ (side l'))
    (α₁ α₂ : B) (a₁ a₂ : Fin (side n)) (k' a Z₁ : ℕ) (Z Z' : Finset (Label m' X))
    (z₁ z₂ : ι → Fin (side n)) (x y : ι → X) (T : Record X (side n)) : Prop :=
  let A := display e I F c S D T L
  let Λ := lines δ t U μ β T
  let χ := fence (n := n) (I := I) Z k'
  let π := labelAt (n := n) (X := X) (I := I) m' k'
  let f := fun j => (Sweep.tick (Sweep.width X I) (z₂ j), y j)
  let h' := fun j => (Sweep.tick (Sweep.width X I) (z₁ j), x j)
  Prepared e δ F c S D T K L h t U β η ∧
  deep δ T (origin Λ A) (position Λ A) L a χ ∧
  perimeter m' k' (spacetime δ t U μ β i T) (origin Λ A) (position Λ A) ⊆ Z' ∧ Z'.Nonempty ∧
  (∀ z ∈ Z', ¬hidden G (shadow G t U μ β (dilate t U) i m' k' T) z) ∧
  Station e F c S D T L α₁ a₁ ∧ Station e F c S D T L α₂ a₂ ∧ α₁ ≠ α₂ ∧
  (∀ j, spare T a₁ (z₁ j)) ∧ (∀ j, spare T a₂ (z₂ j)) ∧
  (∀ j, χ (f j) = 0) ∧ (∀ j, χ (h' j) = 0) ∧
  ∀ j, length G (π (f j)) (π (h' j)) ≤ Z₁

variable [Nonempty J]

def sweptProgram (e : J ↪ X) (δ : I → X) (D : B → Bin n)
    (a₁ a₂ : Fin (side n)) (x : ι → X) (o : Program ι I D) :=
  swept (pinSlot X I a₁) (pinSlot X I a₂)
    (curve e I D (replay e δ D x o.1) o.2 (crew o.1) x)

def inspected
    (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (S : Finset (Coord n)) (D : B → Bin n)
    (t U μ β η : ℝ) (K L h : ℕ) (i : I) (G : Spectral.Grid δ (side l'))
    (α₁ α₂ : B) (a₁ a₂ : Fin (side n)) (k' a Z₁ : ℕ) (Z Z' : Finset (Label m' X))
    (z₁ z₂ : ι → Fin (side n)) (x y : ι → X) (o : Program ι I D) (T : Record X (side n)) : Prop :=
  let A := display e I F c S D T L
  let w := pinSlot X I a₂
  clearing e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂ x y T ∧
  (∀ z, sweptProgram e δ D a₁ a₂ x o z → fence Z k' z = 0) ∧
  ∃ (m : ι → ℕ) (v : ∀ j, Fin (m j+2) → Deck e I F c S D T L)
      (f : MarkSlot o.1 → Deck e I F c S D T L),
    JumpRoster e I F c S D T L (Paths.used v) (replay e δ D x o.1) o.2 f ∧
    assigned v f (crew o.1) ∧
    Spelling δ e (replay e δ D x o.1) (crew o.1) o.1 (Equiv.refl _) ∧
    Paths A (pinSlot X I a₁) m v ∧
    (∀ j, (A (Paths.finish v j)).enters.1 ≤ w ∧ w < (A (Paths.finish v j)).leaves.1) ∧
    (∀ j, (A (Paths.start v j)).enters.2 = x j) ∧ (∀ j, (A (Paths.finish v j)).leaves.2 = y j)

variable {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {T : Record X (side n)} {D : B → Bin n} {K L h : ℕ} {t U μ β η : ℝ} {o : Program ι I D}
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L

variable {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}

local notation "E₁" => Paths.used v

variable [Fintype J] {ν H D₀ R : ℝ} {M : ℕ}
open Wick.Clock.ArrayCore Wick.Clock.Strands
local notation "d₀" => Fintype.card I
local notation "k₀" => Fintype.card ι
local notation "Y" => dilate t U
local notation "τ₀" => (β*scale t U)
local notation "b₀" => (dt (side n)*τ₀)
local notation "Δ" => (duration S τ₀)
local notation "r₀" => Paths.finish v
local notation "W" => marks 𝒜 E₁ r₀

variable {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {s₀ d : Strip X I (side n)}
  {p : Bool}
local notation "t₀" => (pinSlot X I)
local notation "t₁" => (Sweep.tick (Sweep.width X I))
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}
local notation "w₁" => (t₀ a₂)

variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}

variable {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L}
local notation "χ" => (fence (n := n) (I := I) Z k')

local notation "f₀" => (fun j => (t₁ (z₂ j), y j))
local notation "f₁" => (fun j => (t₁ (z₁ j), x j))

local notation "𝒞" => walkCharge e δ S D t U β h x
local notation "κ₁" => ((1+6*η)^K * Real.exp (ν*k₀*Δ +
    walkError d₀ k₀ M K Z'.card H η R (L*b₀) Y (dt (side n)*(β*U/2))))

local notation "𝒜₁" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂ x y
local notation "𝒳" => sweptProgram e δ D a₁ a₂ x

set_option maxHeartbeats 800000 in
theorem Survey.test_price
    (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b') (ha : 𝒜₁ o T) :
    original δ t U μ β i T ≤
      (κ₁ * 𝒞 o T) * forced δ t U μ β i f₀ f₁ (toggle (𝒳 o) T) := by
  obtain ⟨⟨g,hd,hb,hB,hobs,rL,rR,h₀,hz₁,hz₂,hx,hz,hD⟩,hW,m,v,f,rp,ho,_,p₁,hw₁,h₁,h₂⟩ := ha
  exact z.program_price g hd hb hB hobs rp ho rL rR h₀ hz₁ hz₂ p₁ hw₁ h₁ h₂ hW hx hz hD

end AH.Census.Group
