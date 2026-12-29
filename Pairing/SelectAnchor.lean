module

public import Pairing.SelectClass

/-! # Recover a closed path family before fixing the reference in the scene -/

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
variable {test : PinTest X I B C} {mode : Option Bool} {v₀ : Trip X B C I}
local notation "𝜑" => (paint I T φ)
local notation "𝕳" => inspect A A' δ test 𝜑

open Filter
variable {J₀ : ℕ} {lot : Beacon.Bond m X → Fin J₀}
    {ans : Beacon.Bond m X → Prop} {Y₈ : Finset (Beacon.Label m X)}
    {board : Cells ι Y Ω} {mode₀ : Option Bool} {i₀ : I}
    {dist : Beacon.Label m X → Beacon.Label m X → ℕ}

open AH.Mosaic.Atlas
variable {v₁ v₂ : Fin (side n)}

variable {judge : Header X n m → PinTest X I B C}

variable {elect : Header X n m → RawKey X n → PinTest X I B C}
variable {admit : X → X → Option Bool → Route X I A A' → Prop}
    {T₀ : Record X (side n)}
local notation "𝚱" => (Set.range (Table.x M),Set.range (Table.y M),𝜑)

variable {L₈ m₈ : ℕ} {Ω₀ K₁ K₂ : Type} [Nonempty K₁] [Nonempty K₂]
    {G₈ : Spectral.Grid δ L₈} {R₈ : Rules G₈ A A' ι Y J J' Ω₀} {V₈ : X → Prop}
    {M₈ : RouteMenu A A' X K₁ K₂}
local notation "𝕳₂" => R₈.table m₈ σ D H η
local notation "𝕳₃" => RoadTests R₈ T S₁ S₂ L φ base₀ V₈ σ D H
local notation "𝕳₄" => M₈.Matches R₈ m₈ σ D H η
local notation "𝕳₅" => (M₈.issued G₈ m₈ σ D H η)

variable {zone₁ : Finset X} {test₁ : Header X n m → X → X → Option Bool → Route X I A A' → Prop}
    {probe : Record X (side n) → X → Prop}

set_option maxHeartbeats 2000000 in
theorem sieve_anchor (h : 𝐏) (y₀ : 𝙏) (a : 𝑤)
    (hM : M = 𝕳₂) (ht : 𝕳₃) (hm : 𝕳₄) (hc : sameClock T' T)
    (h₁ : selectRaw A A' δ M.mid T 𝕳₅ zone₁ none T' = 𝚱) :
    ∃ (r : ι ≃ Y) (f₀ : ι → Route X I A A'),
      Roll.Background.inside M.tolls.graph M.weight (line r (Label.shut ι)) f₀ univ ∧
      T' = g.frame 𝐄 φ (line r (Label.shut ι)) f₀ univ := by
  obtain ⟨hu,hv⟩ := selectRaw.enclosed hc h₁
  have hp (r : ι ≃ Y) (f₀ : ι → Route X I A A')
      (hv' : ∀ i, ShownRow A A' δ T' M.mid (selectRoute 𝕳₅ zone₁)
        (M.x i) (M.y (r i)) none (f₀ i)) :
      Roll.Background.inside M.tolls.graph M.weight (line r (Label.shut ι)) f₀ univ := by
    have hx := h.geom.x
    rw [hM] at hv' h₁ hu hv hx ⊢
    exact ht.selected_inside hm h.fine hc hx hu hv (congrArg (fun q => q.2.2) h₁) hv'
  exact g.reorder h y₀ a hc h₁ hp

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
