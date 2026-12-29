module

public import Pairing.RawPool

/-! # The preliminary key is independent of which eligible names stayed frozen -/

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
local notation "𝓨" => (fun j => Table.y M (r j))
variable {test : PinTest X I B C} {mode : Option Bool} {v₀ : Trip X B C I}
local notation "𝜑" => (paint I T φ)

open Filter
variable {J₀ : ℕ} {lot : Beacon.Bond m X → Fin J₀}
    {ans : Beacon.Bond m X → Prop} {Y₈ : Finset (Beacon.Label m X)}
    {board : Cells ι Y Ω} {mode₀ : Option Bool} {i₀ : I}
    {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
local notation "𝛪" => line r w
local notation "𝛬" => g.frame 𝐄 φ 𝛪 f₀ univ

open AH.Mosaic.Atlas
variable {v₁ v₂ : Fin (side n)}
local notation "𝑺" => Roll.Background.inside M.tolls.graph M.weight ℓ f₀ univ

variable {judge : Header X n m → PinTest X I B C}
local notation "𝑮₂" => EntryTest M T test

local notation "𝛀" => rawList A A' δ (Table.mid M) test
local notation "𝛁" => rawExterior A A' δ (Table.mid M) test
local notation "𝛂" => (fun i => itinerary δ (first A) (first A') (Table.x M i) (Table.y M (r i)) (Sigma.fst (f₀ i)))
local notation "𝛄" => poolKey A A' δ (Table.mid M) test 𝜑 (Set.range (Table.x M)) (Set.range (Table.y M))

theorem raw_remainder (h : 𝐏) (y₀ : 𝙏) (a : 𝑤) (hw : singly w) (hf : 𝓓)
    (hg : gateUsed w S mode) (hs : 𝑮₂) :
    𝛀 mode 𝐅 = (𝛂 '' (S : Set ι)) ∪ 𝛀 none 𝜑 := by
  have ht := g.trip_peel h y₀ a hw hf (fun j hj => hs.exempt j _ _ (hf.1 j hj))
  unfold rawList
  rw [flags_paint (A := A) h.env.bits,flags_paint (A := A') h.env.bits]
  exact ht.remainder h.inj_mid hg
    (fun j hj => (g.inspect_row h y₀ a hw hf hj).mpr (hs.permit j _ _ (hf.1 j hj)))
    (fun _ _ _ hu => g.inspect_off h y₀ a hw hf hu)

theorem read_pool (h : 𝐏) (y₀ : 𝙏) (a : 𝑤) (hw : singly w) (hf : 𝑺)
    (hg : gateUsed w univ mode) (hs : 𝑮₂) :
    𝛁 mode 𝛬 = 𝛄 := by
  obtain ⟨h₁,h₂⟩ := g.visible_bands h y₀ a hw hf
  refine (rawCode_split (α := M.x) (β₁ := 𝓨) (rows := f₀) (Z := univ)
    (g.raw_remainder h y₀ a hw hf hg hs) (wipe_overlay h₁ h₂ (g.inserts h hw hf).bits)).trans ?_
  rw [all_values,all_picked]

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
