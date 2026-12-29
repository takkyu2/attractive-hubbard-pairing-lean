module

public import Pairing.RidePaths
public import Pairing.SectionEnds
public import Pairing.Leap
public import Pairing.BandBuffer

/-! # An observed moving tile advances time and cannot touch a stationary section -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "𝒟" => Deck e I F c S D T L
local notation "Φ₀" => finePins I T
local notation "𝒜" => display e I F c S D T L

open Wick.Clock.ArrayCore
variable [Fintype B] {i i' : B} {a a' z : Fin (side n)} {s d : Strip X I (side n)}
  {p : Bool} {Z : Finset X}
local notation "t₀" => (pinSlot X I)

omit [Fintype B] in
theorem Tagged.ended (ha : Tagged e F c S T b p s) :
    ∃ u, s.hi = pinSlot X I u ∧ Wire.zIndex n u ∈ b.indices := by
  obtain ⟨j,l,r,hb,h',_,rfl⟩ := ha
  refine ⟨b.stage r,rfl,?_⟩
  simpa [Bin.stage] using b.slot_mem h'.right.1

omit [Fintype B] in
theorem in_strip (hs : s.BoundedBy Φ₀ p p) (ha : T a = none)
    (hl : s.lo ≤ t₀ a) (hr : t₀ a < s.hi) : a ∈ track T s := by
  obtain ⟨l,hl',he⟩ := (fine_some I T).mp hs.first
  obtain ⟨r,hr',_⟩ := (fine_some I T).mp hs.last
  have hn : a ≠ l := fun h => by rw [h,he] at ha; contradiction
  rw [← hl'] at hl
  rw [← hr'] at hr
  refine (Panel.active hs (.inr s.site)).mpr ⟨ha,?_⟩
  rw [← hl',← hr',gateSlot,slot_mem hn]
  exact ⟨lt_of_le_of_ne ((pins_strict X I).le_iff_le.mp hl) hn.symm,
    (pins_strict X I).lt_iff_lt.mp hr⟩

variable (g : Scan e δ F c S D T K L h)
  (r : Ribbon S D L) (h₁ : Station e F c S D T L i a)

include g in
theorem Scan.progress : Progress 𝒜 := by
  rintro ⟨P,hP⟩
  cases P with
  | quiet s p => exact s.lt
  | move s d =>
    obtain ⟨b,ha,hd⟩ := hP
    obtain ⟨z,u,hz⟩ := fired_of_tags ha hd
    have he := hz.jumps g
    exact he.1.trans he.2.2.2

include r h₁ in
theorem Station.quiet_at (y : 𝒟) (ht : across 𝒜 y (t₀ a)) :
    ∃ s p, 𝒜 y = .quiet s p := by
  obtain ⟨P,hP⟩ := y
  change P.enters.1 ≤ t₀ a ∧ t₀ a < P.leaves.1 at ht
  cases P with
  | quiet s p =>
    exact ⟨s,p,rfl⟩
  | move s d =>
    obtain ⟨b,ha,hd⟩ := hP
    obtain ⟨l,hl,hb⟩ := hd.started
    obtain ⟨v,hv,hb'⟩ := ha.ended
    change d.lo ≤ t₀ a ∧ t₀ a < s.hi at ht
    rw [hl,hv] at ht
    have he := (r.straight b).closed hb hb' ((pins_strict X I).le_iff_le.mp ht.1)
      ((pins_strict X I).lt_iff_lt.mp ht.2).le
    have hh : b = i := of_not_not fun hn => disjoint_left.mp (r.fill.1.dis b i hn) he h₁.site
    subst b
    exact (ha.changes h₁.still).elim

include r h₁ in
theorem Station.still_at : stillAt 𝒜 (t₀ a) := by
  intro y hy ht
  obtain ⟨s,p,he⟩ := h₁.quiet_at r y ht
  rw [he] at hy
  exact ⟨s,he.trans (congrArg (Placed.quiet s) hy)⟩

include g r h₁ in
theorem Station.apart (h₂ : Station e F c S D T L i' a') (hn : i ≠ i') :
    cutsApart 𝒜 (t₀ a) (t₀ a') := by
  intro y ht ht'
  obtain ⟨s,p,he⟩ := h₁.quiet_at r y ht
  have hv : availableBlock e F c S D T L (𝒜 y) := y.property
  rw [he] at hv
  rw [across,he] at ht ht'
  have hl := h₁.brief g (r.straight _) hv.1 hv.2 ht.1 ht.2
  have hh := in_strip hv.1 h₂.free ht'.1 ht'.2
  exact disjoint_left.mp (g.layout.dis i i' hn) (hl.1 _ hh) h₂.site

end AH.Census.Group
