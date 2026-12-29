module

public import Pairing.GuardUnique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reassemble on a smaller region without discarding a half move or an open leg -/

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
local notation "𝖠" => Socket.links C₀ ℓ S

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐓" => Socket.links 𝐄 ℓ S
local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

variable {G : Finset (Strip X I (side n))} {i₀ : I}
local notation "𝒱" => Pulse.trim G 𝔸
local notation "𝒾" => Included 𝐓 G
local notation "𝒶" => (fun q : 𝒾 => Ends.row 𝖠 (Subtype.val q))
local notation "𝒸" => (fun q : 𝒾 => Ends.col 𝖠 (Subtype.val q))
local notation "𝒁" => InteriorMove δ t U μ β T 𝐅 G 𝒱 𝐓 𝒶 𝒸 L
local notation "𝒰" => Usable I T G C₀ 𝐄 ℓ base₀ 𝔽 φ S

structure ClosedHere (G : Finset (Strip X I (side n))) (V : Finset (Block X I n))
    (D : Ends (Node X I (side n))) : Prop where
  keep : retained G V
  outer : ∀ i, Pulse.edge G (D.row i) → D.col i ∈ covered G
  inner : ∀ i, D.col i ∈ covered G → D.row i ∈ covered G

omit [AddCommGroup X] in
theorem trim_mono (hs : G ⊆ stock₀) : Pulse.trim G V ⊆ Pulse.trim stock₀ V := by
  intro q hq
  obtain ⟨h,s,ha,hb⟩ := trim_mem.mp hq
  exact trim_mem.mpr ⟨h,s,hs ha,hb⟩

local notation "𝒞" => ClosedHere G 𝔸 𝐓

theorem smaller (h : 𝐏) (hw : singly w) (hf : 𝓓) (hs : G ⊆ stock₀) (hc : 𝒞) : 𝒰 := by
  have u := g.admissible h hw hf
  exact ⟨u.ends,hc.outer,fun s ha => u.gaps s (hs ha),u.disjoint,u.windows,u.clear⟩

set_option maxHeartbeats 1200000 in
theorem extract (h : 𝐏) (hw : singly w) (hf : 𝓓) (hs : G ⊆ stock₀) (hc : 𝒞) : 𝒁 := by
  have hu := g.smaller h hw hf hs hc
  have a := g.inserts h hw hf
  have hg : guarded δ T 𝒱 𝒶 𝒸 := by
    refine a.isolates h.geom h.env ?_ ?_ hw h.apart
    · exact fun _ ha _ hb => h.fix.separate _ (trim_mono hs ha) _ (trim_mono hs hb)
    exact fun q hq i => h.fix.away («ℓ» := ℓ) (Z₀ := S) q (trim_mono hs hq) i.val.val
  have hh : ∀ z, C₀.gain z ≠ C₀.loss z :=
    fun z he => cut_separate h.geom.shows h.apart z (.inl (congrArg Span.site he))
  have hq : ratesIn δ T t U μ β 𝒱 :=
    fun _ hq => h.fix.rates (g.regular h hf) _ (trim_mono hs hq)
  have hv := hu.providers hc.keep hc.inner h.simple
    (fun _ hq => (a.regions h.fix (trim_mono hs hq)).2)
    (fun _ hq => (a.regions h.fix (trim_mono hs hq)).1)
    hq hg (selected_links h.geom.spaces.planes hw hh rfl)
  exact hu.assemble hv (fun _ ha => h.initial.has rfl (hs ha)) hg
    (fun i => small_block (fun _ ha => h.fix.size _ (hs ha)) (hv.within i)) hq

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
