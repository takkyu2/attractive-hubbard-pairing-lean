module

public import Pairing.ExteriorTest
public import Pairing.HavenScene

/-! # The same key is recovered from every accepted, closed or opened, output -/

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
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇

variable [Fintype J] [Fintype J'] {K : ℕ}
local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E
local notation "𝑮" => flags T A' φ
variable {test : PinTest X I B C} {mode : Option Bool} {v₀ : Trip X B C I}
local notation "𝜑" => (paint I T φ)

open Filter
variable {J₀ : ℕ} {lot : Beacon.Bond m X → Fin J₀}
    {ans : Beacon.Bond m X → Prop} {Y₈ : Finset (Beacon.Label m X)}
    {board : Cells ι Y Ω} {mode₀ : Option Bool} {i₀ : I}
    {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
local notation "𝛪" => line r w
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₀ univ
local notation "𝕭" => g.inspection 𝐄 φ U μ i₀ k₀ dist b₇ lot Y₈ π ρ board ans

open AH.Mosaic.Atlas
variable {v₁ v₂ : Fin (side n)}
local notation "𝑨" => g.frame 𝐄 φ (line r' (Label.shut ι)) f₁ univ
local notation "𝑻" => Roll.Background.inside M.tolls.graph M.weight (line r' (Label.shut ι)) f₁ univ
local notation "𝑴" => collectHeader δ t U μ β i₀ k₀ dist b₇ lot Y₈ (Table.mid M) τ₁ v₁ v₂
local notation "𝑶" => (blankRecord T,occupied I v₁ 𝑨,occupied I v₂ 𝑨,restrictAnswer Y₈ ans)

variable {judge : Header X n m → PinTest X I B C}
local notation "𝒟₁" => judge 𝑶
local notation "𝑮₁" => EntryTest M T 𝒟₁
local notation "𝕵" => (enrolled A A' δ (Table.mid M) 𝒟₁ none 𝑨)
local notation "𝕹" => (Finset.image (Table.x M) univ)
local notation "𝕺" => (Finset.image (Table.y M) univ)
local notation "𝙆" => (𝑶,𝕹,𝕺,𝜑)
local notation "𝙎" => g.scene τ₀ τ₁ τ₂ φ board 𝕭 r' f₁

abbrev Exterior (X : Type) (n m : ℕ) :=
  Header X n m × Finset X × Finset X × Record X (side n)

def completeKey (A : B → Bin n) (A' : C → Bin n) (S₁ S₂ : Finset (Coord n))
    (δ : I → X) (p : Bool → X) (judge : Header X n m → PinTest X I B C)
    (front : Option Bool → Record X (side n) → Header X n m)
    (mode : Option Bool) (T : Record X (side n)) : Exterior X n m :=
  let h := front mode T
  (h,exteriorKey A A' S₁ S₂ δ p (judge h) mode T)

local notation "𝕶" => completeKey A A' S₁ S₂ δ (Table.mid M) judge 𝑴

theorem accepted_key [Nonempty B] (h : 𝐏) (y₀ : 𝙏) (a : 𝑤) (hs : 𝑮₁) (hf₀ : 𝑻)
    (hh : ∀ u, 𝕵 u → u ∈ 𝕹) (hl : pinSlot X I v₁ = τ₀)
    (hr : pinSlot X I v₂ = τ₂) (hb : T v₁ = none)
    (hw : singly w) (hg : gateUsed w univ mode₀)
    (ha : Scene.accepted 𝙎 r w f₀) : 𝕶 mode₀ 𝛬 = 𝙆 := by
  have hx := g.read_header h hw hg ha.2 hf₀ (board := board) (π := π) (ρ := ρ)
    (Y₈ := Y₈) (ans := ans) (lot := lot) (b₇ := b₇) (k₀ := k₀) (dist := dist)
    (i₀ := i₀) ha.1 hl hr hb
  unfold completeKey
  rw [hx]
  exact congrArg (Prod.mk 𝑶) (g.recover_lists h y₀ a hw ha.2 hg hs hf₀ hh)

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
