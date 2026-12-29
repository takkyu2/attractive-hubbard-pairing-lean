module

public import Pairing.WalkTest

/-! # Capture every eligible path family and identify the actual endpoint of its word -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wire Spectral Wick Wick.Patch GibbsTrace Sweep.Beacon Wick.Clock.ArrayCore

variable {n l' m' : ℕ} {X I J C B ι : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Fintype ι]
variable [Nonempty J]

variable {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {T : Record X (side n)} {D : B → Bin n} {K L h : ℕ} {t U μ β η : ℝ} {o : Program ι I D}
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
local notation "l₀" => Paths.start v
local notation "r₀" => Paths.finish v
local notation "W" => marks 𝒜 E₁ r₀

variable {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {s₀ d : Strip X I (side n)}
  {p : Bool}
local notation "t₀" => (pinSlot X I)
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}
local notation "u₁" => (t₀ a₁)
local notation "w₁" => (t₀ a₂)

variable {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
  {Z Z' : Finset (Label m' X)}

variable {s : Scripts ι B I} {w : Windows D s}
  {f : MarkSlot s → Deck e I F c S D T L}
local notation "χ" => (fence (n := n) (I := I) Z k')

local notation "κ₁" => ((1+6*η)^K * Real.exp (ν*k₀*Δ +
    walkError d₀ k₀ M K Z'.card H η R (L*b₀) Y (dt (side n)*(β*U/2))))

local notation "𝒜₁" => inspected e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂ x y
local notation "ℙ" => Program ι I D
local notation "𝒵" => clearing e δ F c S D t U μ β η K L h i G α₁ α₂ a₁ a₂ k' a Z₁ Z Z' z₁ z₂ x y

omit [Fintype J] [Nonempty J] [Fintype B] [Fintype ι] [AddCommGroup X] in
theorem step_location {P : Block X I n} {g : Stamp (side n) (Sweep.width X I) → X}
    (h : follows g P) {z : Stamp (side n) (Sweep.width X I)}
    (hl : P.enters.1 < z) (hr : z ≤ P.leaves.1) :
    g z = P.enters.2 ∨ g z = P.leaves.2 := by
  cases P with
  | quiet => exact Or.inl (h _ hl hr)
  | move =>
    obtain ⟨q,_,_,_,_,hf⟩ := h
    rw [hf _ hl hr]
    split
    · exact Or.inl rfl
    exact Or.inr rfl

variable (z : Survey e δ F S D t U μ β ν η K M L h H D₀ R a₁ a₂ m' k' a Z₁ b')
include z

theorem Survey.capture (ha : 𝒵 T) (p₁ : Paths 𝒜 u₁ m v)
    (hw₁ : ∀ j, (𝒜 (r₀ j)).enters.1 ≤ w₁ ∧ w₁ < (𝒜 (r₀ j)).leaves.1)
    (h₁ : ∀ j, (𝒜 (l₀ j)).enters.2 = x j)
    (h₂ : ∀ j, (𝒜 (r₀ j)).leaves.2 = y j)
    (hs : ∀ j b τ, u₁ < τ → τ ≤ w₁ →
      χ (τ,(𝒜 (v j b)).enters.2) = 0 ∧ χ (τ,(𝒜 (v j b)).leaves.2) = 0) :
    ∃ o : ℙ, 𝒜₁ o T := by
  have g : Scan e δ F c S D T K L h := ⟨z.hd,z.band.fill.1,ha.1.clean.read⟩
  obtain ⟨s,w,f,r,ho,hsp,hend⟩ := encode_paths g p₁ h₁ z.band
  refine ⟨⟨s,w⟩,ha,?_,m,v,f,r,ho,hsp,p₁,hw₁,h₁,h₂⟩
  rintro ⟨τ,y'⟩ ⟨hl,hr,j,he'⟩
  change curve e I D (replay e δ D x s) w (crew s) x j τ = y' at he'
  subst y'
  obtain ⟨b,hb,hb'⟩ := p₁.intervals j τ hl (hr.trans (hw₁ j).2.le)
  have hg := r.follows_all g p₁ ho h₁ j b
  rcases step_location hg hb hb' with h'|h'
  · exact (congrArg (fun y => χ (τ,y)) h').trans (hs _ _ _ hl hr).1
  exact (congrArg (fun y => χ (τ,y)) h').trans (hs _ _ _ hl hr).2

theorem Survey.ends (ha : 𝒜₁ o T) (j : ι) : afterAll δ (x j) (o.1 j) = y j := by
  obtain ⟨h₀,_,m,v,f,r,ho,hsp,p₁,_,h₁,h₂⟩ := ha
  have g : Scan e δ F c S D T K L h := ⟨z.hd,z.band.fill.1,h₀.1.clean.read⟩
  exact (r.end_site g p₁ ho h₁ j hsp).trans (h₂ j)

end AH.Census.Group
