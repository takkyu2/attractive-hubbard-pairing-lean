module

public import Pairing.GuardTable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous validity for the electronic recordings of compatible routes -/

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

local notation "𝗑" => Pulse.trim stock₀ 𝔸

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐒" => Insertions δ T A A' S₁ S₂ τ τ' M.x M.y M.mid ℓ f₀ 𝔽 τ₀ τ₁ τ₂ S
local notation "𝐓" => Socket.links 𝐄 ℓ S
local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S
local notation "𝐇" => Included 𝐓 stock₀
local notation "𝐐" => (fun i : 𝐇 => Ends.col 𝖠 (Subtype.val i))
local notation "𝐑" => (fun i : 𝐇 => Ends.row 𝖠 (Subtype.val i))
local notation "𝐎" => InteriorMove δ t U μ β T 𝐅 stock₀ 𝗑 𝐓 𝐑 𝐐 L
local notation "𝐔" => Usable I T stock₀ C₀ 𝐄 ℓ base₀ 𝔽 φ S
local notation "𝐗" => written (M.a i (ℓ i)) (M.a' i (ℓ i)) A A' δ T S₁ S₂ t β (M.x i) (f₀ i) (𝔽 i)

theorem taken (hf : 𝓓) (hi : i ∈ S) : 𝐗 := g.records i _ _ (hf.1 i hi)

theorem inserts (h : 𝐏) (hw : singly w) (hf : 𝓓) : 𝐒 := by
  refine ⟨g.chart h.near hw hf h.simple h.geom.disjoint,
    fun i hi => (g.taken hf hi).segments_of,?_,?_⟩
  · intro i hi
    exact (g.taken hf hi).follows (ticket (hf.1 i hi)).2.2 h.geom.front h.geom.rear
      h.geom.early h.geom.late
  intro i hi
  exact ⟨(h.early _ _ _ (hf.1 i hi)).can,(h.late _ _ _ (hf.1 i hi)).can⟩

theorem packed (h : 𝐏) (hf : 𝓓) : ∀ i ∈ S, packIn stock₀ (𝔽 i) :=
  fun i hi => (g.taken hf hi).packed h.geom.front h.geom.rear h.fix.gaps
    (h.early _ _ _ (hf.1 i hi)).contains (h.late _ _ _ (hf.1 i hi)).contains

theorem regular (h : 𝐏) (hf : 𝓓) : ∀ i ∈ S, ratesIn δ T t U μ β (𝔽 i) := by
  intro i hi
  have he := h.early _ _ _ (hf.1 i hi)
  have hl := h.late _ _ _ (hf.1 i hi)
  obtain ⟨_,_,_,_,hp,ha⟩ := he.reads
  obtain ⟨_,_,_,_,hp',ha'⟩ := hl.reads
  exact (g.taken hf hi).rates h.simple hp hp' ha ha' h.hop h.attr h.temp h.fine h.small
    he.scales hl.scales h.large

theorem admissible (h : 𝐏) (hw : singly w) (hf : 𝓓) : 𝐔 :=
  (g.inserts h hw hf).usable h.geom h.env (h.fix.cover h.geom.shows) h.fix.gaps

theorem inserted (h : 𝐏) (hw : singly w) (hf : 𝓓) : 𝐎 :=
  (g.inserts h hw hf).build h.geom h.env h.fix h.simple hw rfl h.apart h.initial
    (g.packed h hf) (g.regular h hf)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
