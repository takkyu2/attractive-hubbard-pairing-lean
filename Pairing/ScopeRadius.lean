module

public import Pairing.ScopeRegion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Buffers and extent of a union of windows around changed names only -/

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
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}
local notation "𝐵" => BoundedRoutes M π ρ r₁ N

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}
local notation "𝙖" => Beacon.labelAt (X := X) (I := I) (n := n) m k₀

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}
local notation "𝘈" => Beacon.length (m := m) grid₀
local notation "𝘉" => Veil.route 𝘈 p₀

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))
local notation "𝙏" => Yard M T S₁ S₂ L τ₀ τ₁ τ₂ stock₀ base₀ t U μ β η π ρ r₁ r₂ r₃ r₄ p₀ Y₇ Y₅ Q₇ k₀ b₇ H₇

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝛪" => line r' (AH.Label.shut ι)
local notation "𝛭" => Roll.Background.inside M.tolls.graph M.weight 𝛪 f₁ univ

local notation "𝛷" => Socket.links C₀ 𝛪 univ

local notation "𝝙" => g.parts 𝛪 f₁
local notation "𝝚" => joinMoves base₀ 𝝙 univ
local notation "𝝣" => S₆.biUnion (fun j => labels Y₇ π ρ (π (M.x j)) r₁)
local notation "𝝬" => (stock₀.filter fun s => ∃ i ∈ S₆, ρ (π (M.x i)) (π (Span.site s)) ≤ r₂)
local notation "𝝭" => spanOf stock₀ 𝝬 𝝚 𝛷

omit [Fintype J] [Fintype J']

theorem scope_radius (hc : 𝐏) (a : 𝐵) (h₀ : 𝛭) : (∀ s ∈ 𝝭, ∃ i ∈ S₆, ρ (π (M.x i)) (π (Span.site s)) ≤ 𝙇) := by
  intro s ha
  rcases (mem_filter.mp ha).2 with h₁|⟨q,hq,h₁,d,hd,h₂⟩
  · obtain ⟨i,hi,h⟩ := (mem_filter.mp h₁).2
    exact ⟨i,hi,h.trans (Nat.le_add_right ..)⟩
  obtain ⟨hh,i,hi,hr⟩ := mem_filter.mp hd
  refine ⟨i,hi,(a.dist.tri _ (π d.site) _).trans (Nat.add_le_add hr ?_)⟩
  rcases hq with hq|⟨k,rfl⟩
  · have he := (g.inserts hc (.inl rfl) h₀).regions hc.fix (trim_mem.mpr ⟨hq,d,hh,h₂⟩)
    exact (a.leg he.2 h₂ h₁).trans (Nat.le_add_left ..)
  exact False.elim (k.property.elim (fun hx => hx (mem_univ _)) (fun hx => hx rfl))

omit [Fintype Y] in
theorem scope_buffer (y : 𝙏) (a : 𝐵) : (∀ u, ∀ z ∈ 𝝣, 𝘉 (𝙖 u) z < 4096 → Pulse.through 𝝭 u) := by
  intro u z hz hu
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  obtain ⟨ht,hr⟩ := mem_product.mp hz
  have hm := contracted (grid₀ := grid₀) a.dist a.step y.pinch (𝙖 u) z
  have hx : ρ (π z.2) (π u.2) ≤ 4096 :=
    (a.dist.symm _ _).le.trans (hm.trans hu.le)
  have hr' := (mem_filter.mp hr).2
  have hh := y.depth
  have hu' : ρ (π (M.x i)) (π u.2) ≤ r₂ :=
    (a.dist.tri _ _ _).trans ((Nat.add_le_add hr' hx).trans (by omega))
  apply through_sub (y.room i u hu' (time_buffer y.clock ht hu))
  intro s hs he
  exact span_base (G := 𝝬) (filter_subset ..)
    (mem_filter.mpr ⟨hs,i,hi,by rw [he]; exact hu'⟩)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
