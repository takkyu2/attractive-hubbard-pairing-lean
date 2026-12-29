module

public import Pairing.FlatPeel
public import Pairing.ReadInstalled

/-! # The traffic and yard tests give visible bands before and after the central cut -/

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
local notation "𝑡" => (fun j => Prod.fst (Prod.snd (Sigma.fst (f₀ j))))
local notation "𝑎" => (fun j => Prod.fst (Prod.snd (Prod.snd (Sigma.fst (f₀ j)))))
local notation "𝑏" => (fun j => Prod.snd (Prod.snd (Prod.snd (Sigma.fst (f₀ j)))))
local notation "𝑙" => rider 𝐄 ℓ 𝔽
local notation "𝚵" => VisibleBand δ T S₁ A L φ τ (Table.x M) 𝑎 𝑙 S
local notation "𝚿" => VisibleBand δ T S₂ A' L φ τ' 𝑡 𝑏 𝑙 S
local notation "𝑭" => flags T A φ
local notation "𝑮" => flags T A' φ
local notation "𝓙" => (fun j => Sigma.fst (f₀ j))
local notation "𝓨" => (fun j => Table.y M (r j))
local notation "𝑳" => TripPeel δ (first A) (first A') (recorded I 𝐅 A) (recorded I 𝐅 A') 𝑭 𝑮 (Table.mid M) (Table.x M) 𝓨 w 𝓙 S

theorem visible_bands (h : 𝐏) (y : 𝙏) (a : 𝑤) (hw : singly w) (hf : 𝓓) : 𝚵 ∧ 𝚿 := by
  have g₀ := g.inserts h hw hf
  refine ⟨⟨h.geom.front,h.env.first,fun i hi => (g.spots h hw hf hi).1,
    fun _ hi => (a.early _ _ _ (hf.1 _ hi)).observed,
    fun i hi => (g₀.passes i hi).1,fun i hi j hj hn => (g₀.paths.common i hi j hj hn).1,?_⟩,
    ⟨h.geom.rear,h.env.last,fun i hi => (g.spots h hw hf hi).2,
    fun _ hi => (a.late _ _ _ (hf.1 _ hi)).observed,
    fun i hi => (g₀.passes i hi).2,fun i hi j hj hn => (g₀.paths.common i hi j hj hn).2,?_⟩⟩
  · intro i hi k z hz b hb
    have ht (v) (hh : Wire.zIndex n v ∈ S₁) : τ₀ ≤ pinSlot X I v ∧ pinSlot X I v < τ₂ := by
      obtain ⟨hl,hr⟩ := (h.geom.early.exacts v).mp hh
      exact ⟨hl,hr.trans_le h.geom.late.ordered⟩
    exact flat_neighbour h.geom.front h.fix h.simple h.initial h.geom.shows ht h.env.clear
      (y.surround a.bounds subset_union_left (a.bounds.early i _ _ (hf.1 i hi) k) hz) hz hb
  intro i hi k z hz b hb
  have ht (v) (hh : Wire.zIndex n v ∈ S₂) : τ₀ ≤ pinSlot X I v ∧ pinSlot X I v < τ₂ := by
    obtain ⟨hl,hr⟩ := (h.geom.late.exacts v).mp hh
    exact ⟨h.geom.early.ordered.trans hl,hr⟩
  exact flat_neighbour h.geom.rear h.fix h.simple h.initial h.geom.shows ht h.env.clear'
    (y.surround a.bounds subset_union_right (a.bounds.late i _ _ (hf.1 i hi) k) hz) hz hb

theorem trip_peel (h : 𝐏) (y : 𝙏) (a : 𝑤) (hw : singly w) (hf : 𝓓) (he : ∀ j ∈ S, w j = none → ∀ z, (f₀ j).1.1 ≠ M.mid z) : 𝑳 := by
  obtain ⟨h₁,h₂⟩ := g.visible_bands h y a hw hf
  have hc := (g.admissible h hw hf).clear.bits
  have hl : PathPeel δ (first A) (recorded I 𝐅 A) 𝑭 M.x 𝑎 S := by
    exact (flags_paint (A := A) hc).symm ▸ h₁.peel
  have hr : PathPeel δ (first A') (recorded I 𝐅 A') 𝑮 𝑡 𝑏 S := by
    exact (flags_paint (A := A') hc).symm ▸ h₂.peel
  refine ⟨hl,hr,fun i hi => ?_⟩
  have hg := (g.inserts h hw hf).paths
  exact ⟨hl.seen hi,hr.seen hi,hg.left i hi,hg.right i hi,hg.gate i hi,he i hi⟩

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
