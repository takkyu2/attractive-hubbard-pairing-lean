module

public import Pairing.FlatFields
public import Pairing.FlatJudge

/-! # Physical recognition of every enrolled starting point in either sector -/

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
local notation "𝔽" => g.parts ℓ f₀
local notation "𝔸" => joinMoves base₀ 𝔽 S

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

variable [Fintype J] [Fintype J'] {K : ℕ}
local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E
local notation "𝑭" => flags T A φ
local notation "𝑮" => flags T A' φ
variable {test : PinTest X I B C} {mode : Option Bool} {v₀ : Trip X B C I}
local notation "𝜑" => (paint I T φ)
local notation "𝑅" => BinTrip δ (first A) (first A') 𝑭 𝑮 (Table.mid M)
local notation "𝑯" => inspect A A' δ test 𝐅
local notation "𝓜" => enrolled A A' δ (Table.mid M) test
local notation "𝕳" => inspect A A' δ test 𝜑
local notation "𝓓₀" => Roll.Background.inside M.tolls.graph M.weight (line r' (Label.shut ι)) f₁ S
local notation "𝔸₀" => g.frame 𝐄 φ (line r' (Label.shut ι)) f₁ S

theorem inspect_off (h : 𝐏) (y₀ : 𝙏) (a : 𝑤) (hw : singly w) (hf : 𝓓)
    (ha : 𝑅 x y s v₀) : 𝑯 x y s v₀ ↔ 𝕳 x y s v₀ := by
  obtain ⟨h₁,h₂⟩ := g.visible_bands h y₀ a hw hf
  unfold inspect frame
  rw [h₁.foreign_pins ha.early,h₂.foreign_pins ha.late]

theorem reenroll [Nonempty B] (h : 𝐏) (y₀ : 𝙏) (a : 𝑤) (hw : singly w) (hf : 𝓓)
    (he : ∀ j ∈ S, w j = none → ∀ z, (f₀ j).1.1 ≠ M.mid z)
    (hg : gateUsed w S mode)
    (hs : ∀ j ∈ S, 𝑯 (M.x j) (M.y (r j)) (w j) (f₀ j).1)
    (hf₀ : 𝓓₀) (he₀ : ∀ j ∈ S, ∀ z, (f₁ j).1.1 ≠ M.mid z)
    (hh : ∀ u, 𝓜 none 𝔸₀ u → u ∈ S.image M.x) :
    𝓜 mode 𝐅 x ↔ x ∈ S.image M.x := by
  have ht := g.trip_peel h y₀ a hw hf he
  have ht₀ := g.trip_peel h y₀ a (.inl rfl) hf₀ (fun j hj _ => he₀ j hj)
  apply ht.complete ht₀ hg hs hh
  intro u v w hu hv
  exact (g.inspect_off h y₀ a (.inl rfl) hf₀ hu).mpr
    ((g.inspect_off h y₀ a hw hf hu).mp hv)

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
