module

public import Pairing.ExteriorAlone

/-! # Row-wise eligibility is enough for recovery against any permitted neighbours -/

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

variable [Fintype J] [Fintype J'] {K : ℕ}
local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E
local notation "𝑮" => flags T A' φ
variable {test : PinTest X I B C} {mode : Option Bool} {v₀ : Trip X B C I}
local notation "𝜑" => (paint I T φ)
local notation "𝑯" => inspect A A' δ test 𝐅
local notation "𝓜" => enrolled A A' δ (Table.mid M) test

open Filter
variable {J₀ : ℕ} {lot : Beacon.Bond m X → Fin J₀}
    {ans : Beacon.Bond m X → Prop} {Y₈ : Finset (Beacon.Label m X)}
    {board : Cells ι Y Ω} {mode₀ : Option Bool} {i₀ : I}
    {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
local notation "𝛪" => line r w
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₀ univ

open AH.Mosaic.Atlas
variable {v₁ v₂ : Fin (side n)}
local notation "𝑨" => g.frame 𝐄 φ (line r' (Label.shut ι)) f₁ univ
local notation "𝑺" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ univ
local notation "𝑻" => Roll.Background.inside M.tolls.graph M.weight (line r' (Label.shut ι)) f₁ univ

variable {judge : Header X n m → PinTest X I B C}
local notation "𝕹" => (Finset.image (Table.x M) univ)
local notation "𝕺" => (Finset.image (Table.y M) univ)

def individual (test : PinTest X I B C) (T : Record X (side n)) (δ : I → X)
    (x y : X) (s : Option Bool) (v : Route X I A A') :=
  test x y s v.1 (soloPins A δ T x v.1.2.2.1 v.2.1)
    (soloPins A' δ T v.1.2.1 v.1.2.2.2 v.2.2)

structure EntryTest (M : Table δ A A' ι Y J J') (T : Record X (side n))
    (test : PinTest X I B C) : Prop where
  permit : ∀ i l v, M.weight i l v ≠ 0 → individual test T δ (M.x i) (M.y l.y) l.s v
  exempt : ∀ i l v, M.weight i l v ≠ 0 → l.s = none → ∀ z, v.1.1 ≠ M.mid z

local notation "𝑮₂" => EntryTest M T test

theorem inspect_row (h : 𝐏) (y₀ : 𝙏) (a : 𝑤) (hw : singly w) (hf : 𝓓) (hi : i ∈ S) :
    𝑯 (M.x i) (M.y (r i)) (w i) (f₀ i).1 ↔ individual test T δ (M.x i) (M.y (r i)) (w i) (f₀ i) := by
  obtain ⟨h₁,h₂⟩ := g.visible_bands h y₀ a hw hf
  have hv := (g.inserts h hw hf).bits i hi
  have h₀ := h₁.solo_read hi hv.first
  have h₃ := h₂.solo_read hi hv.last
  unfold inspect frame individual
  rw [h₀,h₃]

theorem recover_lists [Nonempty B] (h : 𝐏) (y₀ : 𝙏) (a : 𝑤) (hw : singly w) (hf : 𝑺)
    (hg : gateUsed w univ mode) (hs : 𝑮₂) (hf₀ : 𝑻)
    (hh : ∀ u, 𝓜 none 𝑨 u → u ∈ 𝕹) :
    exteriorKey A A' S₁ S₂ δ M.mid test mode 𝛬 = (𝕹,𝕺,𝜑) := by
  refine (g.read_exterior h y₀ a hw hf
    (fun j hj => hs.exempt j _ _ (hf.1 j hj)) hg
    (fun j hj => (g.inspect_row h y₀ a hw hf hj).mpr (hs.permit j _ _ (hf.1 j hj)))
    hf₀ (fun j hj => hs.exempt j _ _ (hf₀.1 j hj) rfl) hh).trans ?_
  rw [image_perm]

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
