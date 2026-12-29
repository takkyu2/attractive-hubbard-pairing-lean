module

public import Pairing.RideBalance

/-! # Distinct recorded moves cannot link across their tracks -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

variable {n : ℕ} {X I B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {W W' : Finset X} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n}
  {K L h : ℕ} {s d s' d' : Strip X I (side n)} {p : Bool}

variable [Fintype B] {P : Block X I n}

variable {u v w : Fin (side n)} {x y z : X}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}
local notation "𝝮" => (movePool δ S D T L)

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}

theorem movePool.cross : CrossFree δ T 𝝮 := by
  intro P₁ hp P₂ hq hn
  obtain ⟨hw,s₁,d₁,rfl⟩ := movePool.mem.mp hp
  obtain ⟨hu,s₂,d₂,rfl⟩ := movePool.mem.mp hq
  refine or_iff_not_imp_left.mpr fun hbad hadj => ?_
  obtain ⟨a,h₁,h₂⟩ := not_disjoint_iff.mp hbad
  have unique := watched.sole hw hu
  obtain ⟨_,_,_,g,⟨i,hs,hd⟩,_,hv⟩ := hw
  obtain ⟨_,_,_,g',⟨j,_,hd'⟩,_⟩ := hu
  have he : i = j := of_not_not fun hne => disjoint_left.mp (g.layout.dis _ _ hne)
    (hs.inside (g.layout.sub _) h₁) (hd'.inside (g'.layout.sub _) h₂)
  subst j
  exact hn (unique (.inr (Tagged.unique (g.read.moves i) hd
    (hd'.restrict_home (g.layout.sub i) (hadj.elim (fun h => h ▸ show s₁.site ∈ _ from hv.1) (hv.2 _))))))

theorem movePool.size (hp : P ∈ 𝝮) (hs : P.leg s) : (track T s).card ≤ 2*L := by
  obtain ⟨hw,s',d',rfl⟩ := movePool.mem.mp hp
  obtain ⟨_,_,_,g,⟨i,ha,hd⟩,_⟩ := hw
  rcases hs with rfl | rfl
  · exact (ha.small (g.layout.sub i) (g.read.pins i)).2
  exact (hd.small (g.layout.sub i) (g.read.pins i)).2

end AH.Census.Group
