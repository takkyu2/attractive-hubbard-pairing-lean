module

public import Pairing.RideStock

/-! # At most one recorded move per site per bin even with overlapping observations -/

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

variable {t U μ β η : ℝ} {Q : Block X I n}
local notation "𝝿" => (staticPool δ S D T L v S₀ E)

def logged (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (i : B) (P : Block X I n) :=
  ∃ (W : Finset X) (K h : ℕ),
    Scan (Parcel.home W) δ (fun _ => ()) () S D T K L h ∧
    innerSite δ W P.enters.2 ∧ innerSite δ W P.leaves.2 ∧
    ∃ s d, P = .move s d ∧ Tagged (Parcel.home W) (fun _ => ()) () S T (D i) false s ∧
      Tagged (Parcel.home W) (fun _ => ()) () S T (D i) true d

local notation "𝙊" => (logged δ S D T L)

theorem movePool.log (hp : P ∈ 𝝮) : ∃ i, 𝙊 i P := by
  obtain ⟨hw,s',d',rfl⟩ := movePool.mem.mp hp
  obtain ⟨_,_,_,g,⟨i,ha,hd⟩,he,hl⟩ := hw
  exact ⟨i,_,_,_,g,he,hl,_,_,rfl,ha,hd⟩

theorem logged.unique {i : B} (hp : 𝙊 i P) (hq : 𝙊 i Q)
    (ha : P.leg s) (hb : Q.leg d) (he : s.site = d.site) : P = Q := by
  obtain ⟨W₁,_,_,g,hu,hv,s₁,d₁,rfl,hs,hd⟩ := hp
  obtain ⟨_,_,_,g',_,_,s₂,d₂,rfl,hs',hd'⟩ := hq
  have hx : innerSite δ W₁ d.site := by
    rw [← he]
    rcases ha with rfl | rfl
    · exact hv
    exact hu
  have hn := hs'.near_home hd' (g'.read.moves _)
  have ht : s₂.site ∈ W₁ ∧ d₂.site ∈ W₁ := by
    rcases hb with rfl | rfl
    · exact ⟨hx.1,hx.2 _ hn.1⟩
    exact ⟨hx.2 _ hn.2,hx.1⟩
  exact g.alone hs hd (hs'.restrict_home (g.layout.sub _) ht.1)
    (hd'.restrict_home (g.layout.sub _) ht.2)

theorem staticPool.visits (x' : X) :
    (Finset.filter (fun P => ∃ s, P.leg s ∧ s.site = x') 𝝿).card ≤ Fintype.card B := by
  let A := Finset.filter (fun P => ∃ s, P.leg s ∧ s.site = x') 𝝿
  have hx (a : ↥A) := movePool.log (staticPool.sub (mem_filter.mp a.property).1)
  let f (a : ↥A) := Classical.choose (hx a)
  suffices hf : Function.Injective f by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  intro a b' hab
  have ha : 𝙊 (f a) a.val := Classical.choose_spec (hx a)
  rw [hab] at ha
  obtain ⟨s',hs,he⟩ := (mem_filter.mp a.property).2
  obtain ⟨d',hd,he'⟩ := (mem_filter.mp b'.property).2
  exact Subtype.ext (ha.unique (Classical.choose_spec (hx b')) hs hd (he.trans he'.symm))

end AH.Census.Group
