module

public import Pairing.CutFaces

/-! # Static moves survive changes away from both legs -/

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

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}
local notation "𝐄" => terminals I M.x M.y M.mid τ₀ τ₁ τ₂
local notation "𝐏" => ChecksOn M T S₁ S₂ L τ₀ τ₁ τ₂ τ τ' stock₀ base₀ C₀ φ t U μ β η

local notation "𝐅" => g.frame 𝐄 φ ℓ f₀ S

variable {s₀ : Strip X I (side n)}
local notation "𝔽₀" => (overlay φ (rider 𝐄 ℓ 𝔽) S)
local notation "𝔽₁" => (overlay φ (rider 𝐄 (line r' w') (g.parts (line r' w') f₁)) S)
local notation "𝔸₁" => (g.frame 𝐄 φ (line r' w') f₁ S)
local notation "𝓓₁" => Roll.Background.inside M.tolls.graph M.weight (line r' w') f₁ S

theorem outside_net (h : 𝐏) (hw : singly w) (hf : 𝓓)
    (hs : uncolored I T s₀) (hn : s₀ ∉ stock₀) :
    gradient 𝔽₀ s₀ = gradient φ s₀ := by
  have ha := g.admissible h hw hf
  have hz (d) (hd : d ∈ stock₀) : Pulse.unit s₀ d = 0 :=
    ite_eq_right fun (he : s₀ = d) => hn (he.symm ▸ hd)
  rw [Pulse.net,add_eq_left]
  refine sum_eq_zero fun i hi => ?_
  rw [ha.ends.effect hs (ha.windows i hi),pathNet]
  have hq (q) (hq : q ∈ 𝔽 i) : Pulse.incidence s₀ q = 0 :=
    Pulse.untouched (fun hleg => hn (g.packed h hf i hi q hq s₀ hleg))
  rw [sum_eq_zero hq,pending,central,hz _ (h.fix.includes.1 i),
    hz _ (h.fix.includes.2.1 _),hz _ (h.fix.includes.2.2.1 _),
    hz _ (h.fix.includes.2.2.2 _)]
  simp

theorem static_valid (h : 𝐏) (hw : singly w) (hw' : singly w') (hf : 𝓓) (hf' : 𝓓₁)
    (hb : 𝔸₁ = T) (q : Block X I n) (hq : q ∈ base₀)
    (hm : Pulse.moves q) (hv : q.valid (finePins I T)) : q.valid (finePins I 𝐅) := by
  by_cases ht : ∃ s ∈ stock₀, q.leg s
  · have hc : q ∈ Pulse.trim stock₀ 𝔸 := trim_mem.mpr ⟨mem_union_left _ hq,ht⟩
    exact (g.inserted h hw hf).use.build.valid (.inl ⟨q,hc⟩)
  have hp : pinned I T 𝔽₁ := by
    simpa only [hb] using (show pinned I 𝔸₁ 𝔽₁ from
      paint_pins (g.admissible h hw' hf').clear.bits)
  have he (s : Strip X I (side n)) (hs : uncolored I T s) (hleg : q.leg s) :
      gradient 𝔽₀ s = gradient 𝔽₁ s := by
    have hn : s ∉ stock₀ := fun hh => ht ⟨s,hh,hleg⟩
    exact (g.outside_net h hw hf hs hn).trans (g.outside_net h hw' hf' hs hn).symm
  have hp' : pinned I 𝐅 𝔽₀ := paint_pins (g.admissible h hw hf).clear.bits
  obtain ⟨s,d,rfl⟩ := hm
  have hs : uncolored I T s := ⟨_,_,hv.1⟩
  have hd : uncolored I T d := ⟨_,_,hv.2.1⟩
  have hl := hp'.rise (hs.copy paint_clock) (by
    rw [he s hs (.inl rfl),hp.difference hv.1]; norm_num [bit])
  have hr := hp'.fall (hd.copy paint_clock) (by
    rw [he d hd (.inr rfl),hp.difference hv.2.1]; norm_num [bit])
  exact ⟨hl,hr,hl.apart hr⟩

end Recorder
end Table
end Passage
end AH.Census.Group.Heat.Motion
