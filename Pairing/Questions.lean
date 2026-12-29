module

public import Pairing.Response
public import Pairing.Cell
public import Pairing.UpperPlane

/-! # Physical statements in the submission -/

@[expose] public section
noncomputable section
namespace AH

open Classical Matrix Filter Topology NormedSpace

section
variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]

/-- A pair twist of φ assigns half this phase to either spin around the torus. -/
def pairFree (δ : I → X) (t U μ β : ℝ) (i : I) (L : ℕ) (φ : ℝ) :=
  free β (twisted δ t U μ i false (φ / (((2 : ℕ) : ℝ) * L)))

def helicity (δ : I → X) (t U μ β : ℝ) (i : I) (L : ℕ) :=
  (L : ℝ)^2 / Fintype.card X * deriv (deriv (pairFree δ t U μ β i L)) 0

end

def CAR : Prop :=
  ∀ (X : Type) [Fintype X] (s r : Bool) (x y : X),
    c s x * c r y + c r y * c s x = 0 ∧
    c s x * (c r y)ᵀ + (c r y)ᵀ * c s x = if s = r ∧ x = y then 1 else 0

/-- The flux is a pair angle. The positive forward hop of either spin
has multiplier exp(i a) with a = φ/(2L). -/
def TwistLaw : Prop :=
  ∀ (X I : Type) [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
    (t U μ β : ℝ) (i : I) (L : ℕ), 0 < β →
    (H δ t U μ).IsSymm ∧ 0 < Z δ t U μ β ∧
    (∀ a, twisted δ t U μ i false a = complexify (H δ t U μ) +
      change (forward δ t i false) a + change (forward δ t i true) a) ∧
    (∀ a, (twisted δ t U μ i false a).IsHermitian ∧
      0 < (exp ((-β) • twisted δ t U μ i false a)).trace.re ∧
      (exp ((-β) • twisted δ t U μ i false a)).trace.im = 0) ∧
    HasDerivAt (pairFree δ t U μ β i L) 0 0 ∧
    DifferentiableAt ℝ (deriv (pairFree δ t U μ β i L)) 0

def threshold (K : ℝ) := 10^24 + 128*(256*(K+1)^2)
def layer (K ν : ℝ) := 128*(cell K ν:ℝ)

def PairBounds (c₃ c₂ α K ν t U β : ℝ) (l : ℕ) : Prop :=
  let d₃ := density (cubic l) t U (chem 3 t U ν) β
  let d₂ := density (square l) t U (chem 2 t U ν) β
  ν/1600000 ≤ d₃ ∧ d₃ ≤ 525000*ν ∧ d₃ < 1/((2:ℕ):ℝ) ∧
  target K ν/1600000 ≤ d₂ ∧ d₂ ≤ 525000*target K ν ∧ d₂ < 1/((2:ℕ):ℝ) ∧
  (∀ x y, c₃ * (Real.sqrt ν)^3 ≤ G (cubic l) t U (chem 3 t U ν) β x y) ∧
  c₃ * (Real.sqrt ν)^3 ≤ uniform (cubic l) t U (chem 3 t U ν) β ∧
  0 < power t U β K ν ∧
  (∀ x y, c₂ * ν * (1+(R (y-x):ℝ))^(-α) ≤ G (square l) t U (chem 2 t U ν) β x y) ∧
  (∀ x y, G (square l) t U (chem 2 t U ν) β x y ≤
    1200000*target K ν*(1+(R (y-x):ℝ))^(-power t U β K ν))

def residue (t U : ℝ) (d l : ℕ) :=
  65536*scale t U*(side l:ℝ)^d*(1/((2:ℕ):ℝ):ℝ)^(side l)

def FluxBounds (K ν t U β : ℝ) (l : ℕ) : Prop :=
  (∀ i, 1/(256*layer K ν*β) - residue t U 3 l ≤
      helicity (cubic l) t U (chem 3 t U ν) β i (side l) ∧
    helicity (cubic l) t U (chem 3 t U ν) β i (side l) ≤ 160000000*scale t U*ν) ∧
  (∀ i, 1/(256*1*β) - residue t U 2 l ≤
      helicity (square l) t U (chem 2 t U ν) β i (side l) ∧
    helicity (square l) t U (chem 2 t U ν) β i (side l) ≤ 110000000*scale t U*target K ν)

/-- For every fixed finite inverse temperature in the window, all axes
have positive bounds independent of the volume. -/
def Superfluid (K ν t U β : ℝ) : Prop :=
  0 < 1/(512*layer K ν*β) ∧ 0 < 1/(512*1*β) ∧
  (∀ᶠ l in atTop,
    (∀ i, 1/(512*layer K ν*β) ≤ helicity (cubic l) t U (chem 3 t U ν) β i (side l)) ∧
    (∀ i, 1/(512*1*β) ≤ helicity (square l) t U (chem 2 t U ν) β i (side l))) ∧
  Tendsto (fun l => (Fintype.card (Plane l):ℝ) *
    uniform (square l) t U (chem 2 t U ν) β) atTop atTop ∧
  Tendsto (fun l => uniform (square l) t U (chem 2 t U ν) β) atTop (𝓝 0)

/-- The same hopping interval works for both dimensions, every temperature
in the window and all sufficiently large side lengths l + 4 of either parity. -/
def LowTemperature : Prop :=
  ∀ K : ℝ, 10^25 ≤ K → ∃ c₃ c₂ α ν₀ : ℝ,
    0 < c₃ ∧ 0 < c₂ ∧ 0 < α ∧ α < 1 ∧ 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → 0 < target K ν ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t U : ℝ, 0 < t → 0 < U → t/U < ε →
        (∀ᶠ l in atTop, ∀ β : ℝ, threshold K ≤ ν*(β*scale t U) →
          PairBounds c₃ c₂ α K ν t U β l ∧ FluxBounds K ν t U β l) ∧
        (∀ β : ℝ, threshold K ≤ ν*(β*scale t U) → Superfluid K ν t U β)

end AH
