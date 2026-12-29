module

public import Pairing.ExteriorAnswer
public import Pairing.CutFaces

/-! # Read the common clock, occupied faces and tested answers independently of a table -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "ℓ" => line r w

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {s₀ : Strip X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
    {Y₇ Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {b₇ H₇ : ℝ}

variable [Fintype J] [Fintype J'] {K : ℕ}
variable {test : PinTest X I B C} {mode : Option Bool} {v₀ : Trip X B C I}

open Filter
variable {J₀ : ℕ} {lot : Beacon.Bond m X → Fin J₀}
    {ans : Beacon.Bond m X → Prop} {Y₈ : Finset (Beacon.Label m X)}
    {board : Cells ι Y Ω} {mode₀ : Option Bool} {i₀ : I}
    {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
local notation "𝛪" => line r w
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₀ univ
local notation "𝕭" => g.inspection 𝐄 φ U μ i₀ k₀ dist b₇ lot Y₈ π ρ board ans
local notation "𝕯" => (r,w,f₀)
local notation "𝕴" => Frame.Tests.accepted 𝕭 𝕯

open AH.Mosaic.Atlas
variable {v₁ v₂ : Fin (side n)}
local notation "𝑨" => g.frame 𝐄 φ (line r' (Label.shut ι)) f₁ univ
local notation "𝑺" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ univ
local notation "𝑻" => Roll.Background.inside M.tolls.graph M.weight (line r' (Label.shut ι)) f₁ univ

abbrev Header (X : Type) (n m : ℕ) :=
  Record X (side n) × Finset X × Finset X × (Beacon.Bond m X → Prop)

def restrictAnswer (Z : Finset (Beacon.Label m X)) (a : Beacon.Bond m X → Prop)
    (z : Beacon.Bond m X) := z.1 ∈ Z ∧ a z

def collectHeader (δ : I → X) (t U μ β : ℝ) (i₀ : I) (k : ℕ)
    (d : Beacon.Label m X → Beacon.Label m X → ℕ) (b : ℝ) (lot : Beacon.Bond m X → Fin J₀)
    (Z : Finset (Beacon.Label m X)) (p : Bool → X) (τ₁ : Stamp (side n) (Sweep.width X I))
    (v₁ v₂ : Fin (side n)) (mode : Option Bool) (T : Record X (side n)) : Header X n m :=
  (blankRecord T,occupied I v₁ T,occupied I v₂ T,
    restrictAnswer Z (measureAt δ t U μ β i₀ k d b lot p τ₁ mode T))

local notation "𝑴" => collectHeader δ t U μ β i₀ k₀ dist b₇ lot Y₈ (Table.mid M) τ₁ v₁ v₂

local notation "𝑶" => (blankRecord T,occupied I v₁ 𝑨,occupied I v₂ 𝑨,restrictAnswer Y₈ ans)

omit [Fintype J] [Fintype J'] in
theorem read_header (h : 𝐏) (hw : singly w) (hg : gateUsed w univ mode₀)
    (hf : 𝑺) (hf₀ : 𝑻) (ha : 𝕴) (hl : pinSlot X I v₁ = τ₀)
    (hr : pinSlot X I v₂ = τ₂) (hb : T v₁ = none) : 𝑴 mode₀ 𝛬 = 𝑶 := by
  have hx := (g.acceptance_full hw hg).mp ha
  refine Prod.ext (blank_eq (show sameClock T 𝛬 from paint_clock)).symm
    (Prod.ext (g.same_face h hw (.inl rfl) hf hf₀ rfl (.inl ⟨hl,hb⟩)) (Prod.ext
      (g.same_face h hw (.inl rfl) hf hf₀ rfl (.inr hr)) ?_))
  funext z
  exact propext (and_congr_right fun hz => hx _ hz _)

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
