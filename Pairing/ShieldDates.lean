module

public import Pairing.VisitEdit
public import Pairing.SocketBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three distinct idle-row labels and the spatial reach of every reserved endpoint -/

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
local notation "a₀" => M.a i l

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

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N
local notation "𝑉" => Socket.viable M.weight ℓ
local notation "𝑋" => (fun i => π (M.x i))

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙖" => Beacon.labelAt (X := X) (I := I) (n := n) m k₀
local notation "𝙘" => (fun z : Beacon.Label m X => π (Prod.snd z))
local notation "𝙙" => Socket.project 𝐄 𝙖
local notation "𝙚" => Socket.nearby 𝐄 𝙖 ℓ 𝙘 ρ 𝑋 r₁
local notation "𝙤" => Socket.Planes 𝙙

structure Dates (X I : Type) [Fintype I] [Fintype X] [AddCommGroup X]
    (S S' : Finset (Coord n)) (u v w : Stamp (side n) (Sweep.width X I))
    (Y₇ : Finset (Coord m)) (k : ℕ) : Prop where
  early : Beacon.bandOf m k u ∈ Y₇
  middle : Beacon.bandOf m k v ∈ Y₇
  late : Beacon.bandOf m k w ∈ Y₇
  front : Beacon.bandOf m k u ≠ Beacon.bandOf m k v
  rear : Beacon.bandOf m k w ≠ Beacon.bandOf m k v
  across : Beacon.bandOf m k u ≠ Beacon.bandOf m k w
  pins : ∀ i, Wire.zIndex n i ∈ S ∪ S' → Beacon.bandOf m k (pinSlot X I i) ∈ Y₇

def labels (Y₇ : Finset (Coord m)) (π : X → Ω) (ρ : Ω → Ω → ℕ) (o : Ω) (r : ℕ) :=
  Y₇ ×ˢ (univ.filter fun x => ρ o (π x) ≤ r)

local notation "𝙛" => Dates X I S₁ S₂ τ₀ τ₁ τ₂ Y₇ k₀

omit [Fintype J] [Fintype J']

theorem planes (hc : 𝐏) (hd : 𝙛) : 𝙤 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact fun _ _ he => hc.geom.x (congrArg Prod.snd he)
  · exact fun _ _ he => hc.geom.y (congrArg Prod.snd he)
  · exact fun _ _ he => hd.front (congrArg Prod.fst he)
  · exact fun _ _ he => hd.rear (congrArg Prod.fst he)
  · exact fun _ _ he => hd.across (congrArg Prod.fst he)
  · exact fun _ _ he => hd.front (congrArg Prod.fst he)
  exact fun _ _ he => hd.rear (congrArg Prod.fst he)

omit [Fintype ι] [Fintype Y] in
theorem near_labels (a : 𝐵) (hv : 𝑉) : 𝙚 := by
  apply Socket.near_of a.dist (fun _ => rfl)
  · intro i
    obtain ⟨v,hv⟩ := hv i
    rw [a.dist.symm]
    exact a.endpt _ _ _ hv
  intro i b hb
  obtain ⟨v,hv⟩ := hv i
  exact (a.pins _ _ _ hv b hb).symm

omit [Fintype ι] [Fintype Y] [Fintype B] [Fintype C] [Nonempty J] [Nonempty J'] in
theorem owned_time (hd : 𝙛) : (∀ x, Socket.owns 𝐄 𝙖 ℓ i x → Prod.fst x ∈ Y₇) := by
  rintro x (rfl|rfl|⟨_,rfl|rfl⟩)
  · exact hd.early
  · exact hd.late
  · exact hd.middle
  exact hd.middle

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
