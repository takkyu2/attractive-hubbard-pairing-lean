module

public import Pairing.PinRoster

/-! # A registered set of paths replays the entire record, including fine slots -/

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
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇

variable [Fintype J] [Fintype J'] {K : ℕ}
local notation "𝑤" => CheckedFields M T S₁ S₂ φ π ρ r₁ N K L R t U β η E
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

local notation "𝛂" => (fun i => itinerary δ (first A) (first A') (Table.x M i) (Table.y M (r i)) (Sigma.fst (f₀ i)))
variable {admit : X → X → Option Bool → Route X I A A' → Prop}
    {T₀ : Record X (side n)}
local notation "𝚭" => ShownRow A A' δ T' (Table.mid M) admit
local notation "𝚮" => (fun j => 𝚭 (Table.x M j) (Table.y M (r j)) (w j) (f₀ j))
local notation "𝚯" => (pinCheck A A' δ T₀ admit)
local notation "𝚰" => rawExterior A A' δ (Table.mid M) 𝚯
local notation "𝚱" => (Set.range (Table.x M),Set.range (Table.y M),𝜑)

theorem replay (h : 𝐏) (y₀ : 𝙏) (a : 𝑤) (hw : singly w) (hf : 𝑺)
    (ht : ∀ i, 𝚮 i) (hu : wipe A A' (Set.range 𝛂) T' = 𝜑) : T' = 𝛬 := by
  have hc : sameClock T' T := by
    have he : sameClock T' (wipe A A' (Set.range 𝛂) T') := wipe_clock
    rw [hu] at he
    have hp : sameClock T 𝜑 := paint_clock
    exact fun u x => (he u x).trans (hp.swap u x)
  obtain ⟨h₁,h₂⟩ := g.visible_bands h y₀ a hw hf
  have hb := (g.inserts h hw hf).bits
  have hv := wipe_overlay (β₁ := 𝓨) h₁ h₂ hb
  rw [all_values] at hv
  apply restore_rows (α := M.x) (γ := M.y) (r := r) (f₀ := f₀) (hu.trans hv.symm)
  · intro i
    exact (ht i).left.trans ((solo_same hc).trans
      (h₁.solo_read (mem_univ i) (hb i (mem_univ i)).first).symm)
  intro i
  exact (ht i).right.trans ((solo_same hc).trans
    (h₂.solo_read (mem_univ i) (hb i (mem_univ i)).last).symm)

theorem reorder (h : 𝐏) (y₀ : 𝙏) (a : 𝑤) (hc : sameClock T' T₀)
    (he : 𝚰 none T' = 𝚱)
    (hs : ∀ (r : ι ≃ Y) (f₀ : ι → Route X I A A'),
      (∀ i, 𝚭 (M.x i) (M.y (r i)) none (f₀ i)) →
      Roll.Background.inside M.tolls.graph M.weight (line r (Label.shut ι)) f₀ univ) :
    ∃ (r : ι ≃ Y) (f₀ : ι → Route X I A A'),
      Roll.Background.inside M.tolls.graph M.weight (line r (Label.shut ι)) f₀ univ ∧
      T' = g.frame 𝐄 φ (line r (Label.shut ι)) f₀ univ := by
  obtain ⟨r,f,ha,hb⟩ := pinCheck.register hc h.inj_mid h.geom.x h.geom.y he
  have hv := hs r f ha
  exact ⟨r,f,hv,g.replay h y₀ a (.inl rfl) hv ha hb⟩

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
