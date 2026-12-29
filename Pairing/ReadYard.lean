module

public import Pairing.ReadAssembled
public import Pairing.ShieldScale

/-! # Recover both words and their times using the checked spatial and temporal margins -/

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
local notation "𝓓" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ S

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

variable {s₀ : Strip X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
    {Y₇ Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {b₇ H₇ : ℝ}
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇
local notation "𝐵" => BoundedRoutes M π ρ r₁ N

omit [Fintype ι] [Fintype Y] in
theorem Yard.surround (y : 𝙏) (a : 𝐵)
    {S₀ : Finset (Coord n)} (hs : S₀ ⊆ S₁ ∪ S₂)
    (hx : ρ (π (M.x i)) (π x) ≤ r₁) (he : Photo.adjacent δ x e) : encloses stock₀ S₀ e := by
  have hp : ρ (π x) (π e) ≤ 1 := by
    rcases he with rfl|h
    · rw [a.dist.self]; omega
    exact a.step _ _ h
  intro u hu
  have hh := y.depth
  refine (y.room i (pinSlot X I u,e)
    ((a.dist.tri _ _ _).trans ((Nat.add_le_add hx hp).trans (by omega))) ?_).1
  exact ⟨_,y.dates.pins u (hs hu),by simp [rad]⟩

theorem trace_in_yard (h : 𝐏) (y : 𝙏) (a : 𝐵) (hw : singly w) (hf : 𝓓) (hi : i ∈ S) :
    Traceable A A' δ 𝐅 (M.x i) (M.y (r i)) M.mid (w i) (f₀ i) := by
  apply g.traceable h hw hf hi
  · intro b _ u hu
    rw [← as_bin] at hu
    exact y.surround a subset_union_left (a.early _ _ _ (hf.1 i hi) _) hu
  intro b _ u hu
  rw [← as_bin] at hu
  exact y.surround a subset_union_right (a.late _ _ _ (hf.1 i hi) _) hu

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
