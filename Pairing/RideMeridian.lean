module

public import Pairing.RideClose
public import Pairing.GuardPair

/-! # Protection of clock cuts by observed stationary bins -/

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
local notation "ℳ" => watched δ S D T L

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
local notation "𝝾" => (guardStock δ S D T L t U μ β)

local notation "𝞃" => (fun z : Fin (side n) => Wire.zIndex n z ∈ S)


def Cleared (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v : Fin (side n)) (x : X) :=
  Wire.zIndex n v ∈ S ∧ closeMarks S T L x ∧ ∃ W : Finset X, innerSite δ W x ∧
    ∀ (i : B) (u : Fin (side n)), Wire.zIndex n u ∈ (D i).indices →
      u.val < v.val+2*L → v.val < u.val+2*L →
        stays (fun _ : ↥W => ()) () (D i) (projected (Parcel.home W) S T)

def Cool (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (t U μ β : ℝ) (s : Strip X I (side n)) :=
  s ∈ guardStock δ S D T L t U μ β ∧ ∃ v,
    holdsAt s (pinSlot X I v,s.site) ∧ Cleared δ S D T L v s.site

local notation "𝞇" => (Cool δ S D T L t U μ β)

theorem watched.inside (hp : ℳ P) (hs : P.leg s) (hu : u ∈ track T s) : 𝞃 u := by
  obtain ⟨_,_,_,g,ha,_⟩ := hp
  cases P with
  | quiet a p' =>
    change s = a at hs
    subst s
    exact ha.2.2.1 _ hu
  | move a e =>
    obtain ⟨i,hl,hr⟩ := ha
    apply g.layout.sub i
    rcases hs with rfl | rfl
    · exact hl.inside (g.layout.sub i) hu
    exact hr.inside (g.layout.sub i) hu

theorem guardStock.inside (hs : s ∈ 𝝾) (hu : u ∈ track T s) : 𝞃 u := by
  obtain ⟨k,hk⟩ := mem_stock.mp (guardStock.sub hs)
  exact watched.inside k.property hk hu

theorem guardStock.gaps (hs : s ∈ 𝝾) : uncolored I T s :=
  movePool.assembly.colors (guardStock.sub hs)

theorem Cool.separate (hc : 𝞇 s) (hp : P ∈ 𝝮) (hd : P.leg d)
    (hn : Photo.adjacent δ s.site d.site) : Disjoint (track T s) (track T d) := by
  obtain ⟨hs,v',ha,hv,he,W₁,hw,hg⟩ := hc
  have hb : d.site ∈ W₁ := hn.elim (fun h => h ▸ hw.1) (hw.2 _)
  apply disjoint_left.mpr
  intro u' hu hd'
  have hx := guardStock.gaps hs
  have hi := guardStock.inside hs hu
  have hm := (holds_iff.mp ha).2
  have h₁ := he.span hx hv hi hm.1 (track_inside hx hu).2.le
  have h₂ := he.span hx hi hv (track_inside hx hu).1 hm.2
  obtain ⟨hw',s',d',rfl⟩ := movePool.mem.mp hp
  obtain ⟨_,_,_,g,⟨i,hl,hr⟩,_⟩ := hw'
  rcases hd with rfl | rfl
  · exact (hl.restrict_home (g.layout.sub _) hb).changes
      (hg i u' (hl.inside (g.layout.sub _) hd') h₁ h₂)
  exact (hr.restrict_home (g.layout.sub _) hb).changes
    (hg i u' (hr.inside (g.layout.sub _) hd') h₁ h₂)

end AH.Census.Group
