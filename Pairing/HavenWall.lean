module

public import Pairing.ShieldPrices
public import Pairing.PulseFromClosed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single window for every supported route and its unused ends -/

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

local notation "𝐓" => Socket.links 𝐄 ℓ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N
local notation "𝑉" => Socket.viable M.weight ℓ

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙖" => Beacon.labelAt (X := X) (I := I) (n := n) m k₀
local notation "𝙛" => Dates X I S₁ S₂ τ₀ τ₁ τ₂ Y₇ k₀

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}
local notation "𝘈" => Beacon.length (m := m) grid₀
local notation "𝘉" => Veil.route 𝘈 p₀

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛢" => univ.biUnion (fun j => labels Y₇ π ρ (π (M.x j)) r₁)
local notation "𝛤" => Beacon.fence (n := n) (I := I) 𝛢 k₀
local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛫" => Socket.links 𝐄 𝛪 univ

omit [Fintype J] [Fintype J']

omit [Fintype Y] in
theorem common_buffer (y : 𝙏) (a : 𝐵) : (∀ u, ∀ z ∈ 𝛢, 𝘉 (𝙖 u) z < 4096 → Pulse.through stock₀ u) := by
  intro u z hz hu
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
  obtain ⟨ht,hr⟩ := mem_product.mp hi
  have hm := contracted (grid₀ := grid₀) a.dist a.step y.pinch (𝙖 u) z
  have hx : ρ (π z.2) (π u.2) ≤ 4096 :=
    (a.dist.symm _ _).le.trans (hm.trans hu.le)
  have hr' := (mem_filter.mp hr).2
  have hh := y.depth
  exact y.room i u ((a.dist.tri _ _ _).trans ((Nat.add_le_add hr' hx).trans (by omega)))
    (time_buffer y.clock ht hu)

omit [Fintype Y] in
theorem links_hidden (hd : 𝙛) (a : 𝐵) (hv : 𝑉) : (∀ z, 𝛤 (Ends.row 𝐓 z) = 0) ∧ (∀ z, 𝛤 (Ends.col 𝐓 z) = 0) := by
  have he (z : (𝐓).idx) := (𝐄).owners 𝙖 z.property
  constructor <;> intro z <;> unfold Beacon.fence <;> apply ite_eq_left
  · exact (mem_biUnion.mpr ⟨z.val,mem_univ _,owned_labels hd a hv _ (he z).1⟩)
  exact (mem_biUnion.mpr ⟨z.val,mem_univ _,owned_labels hd a hv _ (he z).2⟩)

theorem columns_known (hc : 𝐏) : (∀ z, Ends.col 𝐓 z ∈ covered stock₀) := by
  intro z
  exact ((hc.fix.cover hc.geom.shows).at_link («ℓ» := ℓ) (Z₀ := S) z.val).2

omit [Fintype Y] [Fintype B] [Fintype C] [AddCommGroup X] [Nonempty J] [Nonempty J'] in
theorem none_needed (z : (𝛫).idx) : False :=
  z.property.elim (fun h => h (mem_univ _)) (fun h => h rfl)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
