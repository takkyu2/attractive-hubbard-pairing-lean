module

public import Pairing.ShieldDates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite mask follows nonlocal auxiliary links once and stays within the prescribed bands -/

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

local notation "𝔓" => insert i S
local notation "𝔑" => Socket.links 𝐄 ℓ 𝔓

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
local notation "𝙚" => Socket.nearby 𝐄 𝙖 ℓ 𝙘 ρ 𝑋 r₁
local notation "𝙛" => Dates X I S₁ S₂ τ₀ τ₁ τ₂ Y₇ k₀
local notation "𝙜" => (π (M.x i))
local notation "𝙝" => labels Y₇ π ρ 𝙜 r₁
local notation "𝙞" => Socket.extend 𝐄 𝙖 ℓ 𝙝
local notation "𝙟" => Beacon.fence (n := n) (I := I) 𝙞 k₀

omit [Fintype J] [Fintype J']

omit [Fintype ι] [Fintype Y] in
theorem owned_labels (hd : 𝙛) (a : 𝐵) (hv : 𝑉) : (∀ z, Socket.owns 𝐄 𝙖 ℓ i z → z ∈ 𝙝) := by
  intro z hz
  exact mem_product.mpr ⟨owned_time hd _ hz,mem_filter.mpr ⟨mem_univ _,near_labels a hv i z hz⟩⟩

omit [Fintype ι] [Fintype Y] in
theorem extend_case {Z₀ U₀ : Type} [Fintype U₀] {C : Socket ι Y Z₀} {f : Z₀ → U₀}
    {l₀ : ι → Pick Y} {P : Finset U₀} {x : U₀} (hx : x ∈ C.extend f l₀ P) :
    x ∈ P ∨ ∃ i, C.owns f l₀ i x :=
  (mem_filter.mp hx).2.imp_right fun ⟨i,hi,_⟩ => ⟨i,hi⟩

omit [Fintype ι] [Fintype Y] in
theorem mask_radius (hd : 𝙛) (a : 𝐵) (hv : 𝑉) : (∀ z ∈ 𝙞, Prod.fst z ∈ Y₇ ∧ ρ 𝙜 (π (Prod.snd z)) ≤ r₁ + 2*r₁) := by
  intro z hz
  have hn : 𝙚 := near_labels a hv
  constructor
  · rcases extend_case hz with he|⟨j,hj⟩
    · exact (mem_product.mp he).1
    exact owned_time hd _ hj
  exact hn.radius (P := 𝙝) a.dist
    (fun _ hy => (mem_filter.mp (mem_product.mp hy).2).2) z hz

theorem mask_ends (hc : 𝐏) (hd : 𝙛) (hw : singly w) : (∀ u v, Ends.port 𝐓 u v ∨ Ends.port 𝔑 u v → 𝙟 u = 𝙟 v) := by
  have he := (planes hc hd).owned r hw
  intro u v h
  exact h.elim (he.port_align (P := 𝙝) (χ := 𝙟) (fun x => by
    unfold Beacon.fence; split <;> simp))
    (he.port_align (P := 𝙝) (χ := 𝙟) (fun x => by
    unfold Beacon.fence; split <;> simp))

omit [Fintype Y] in
theorem mask_off (hd : 𝙛) (a : 𝐵) (hv : 𝑉) : (∀ u v, 𝙟 u ≠ 0 → (Ends.port 𝐓 u v ↔ Ends.port 𝔑 u v)) := by
  apply Socket.port_eq (π := 𝙖) (i := i)
  · intro j hj; simp [hj]
  intro x hx
  exact ite_eq_left ((𝐄).included 𝙖 ℓ 𝙝 (owned_labels hd a hv _ hx))

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
