module

public import Pairing.RideReturn

/-! # Recover the jump of a given label whenever it starts in the restricted rows -/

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
local notation "t₀" => pinSlot X I

variable {Y : Finset X} {a₁ a₂ : Fin (side n)}
  {V W₀ P₀ Q₀ : Type} {ω : Heat.Windows V W₀ P₀ Q₀ B}

open Sweep.Beacon
variable [Fintype V] [Fintype W₀] [Fintype P₀] [Fintype Q₀]
  {M m' l' k' a Z₁ : ℕ} {t U μ β ν η H D₀ R b' θ : ℝ} {i : I}
  {G : Spectral.Grid δ (side l')} {Z Z' : Finset (Label m' X)} {α₁ α₂ : B}

variable {Y₁ : Finset X} {ι : Type} [Fintype ι] {q : ι ↪ X}

open Heat.Motion Heat.Motion.Passage
variable [Nonempty ↥W] {q₀ : ι → X} {j₀ : ι}
variable (F₇ : Fleet δ W S D T K L h a₁ v a₂ Y₁ Y q₀)
local notation "𝙶" => (F₇.words j₀)
local notation "𝙺" => (q₀ j₀)
local notation "𝚀" => (F₇.scan.tiled (t := 0) (U := 0) (μ := 0) (β := 0))
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚗" => (𝙶 ∘ d₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)
local notation "𝚚" => (F₇.pieces d₁ j₀)
local notation "𝚜" => (F₇.ticketAt d₁ j₀)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}
local notation "𝝖" => (assignedTo δ S D T L v)

variable (hW : ∀ x ∈ Y, innerSite δ W x) (hR : ∀ j, j ∈ Set.range f₁ ↔ q₀ j ∉ E)

include g₁ hW

theorem Fleet.regain (ho : 𝝖 (.move s d) 𝙺) (hs : startsIn S₁ (.move s d)) :
    Placed.move s d ∈ 𝚚 := by
  obtain ⟨u',he,hu⟩ := hs
  change d.lo = t₀ u' at he
  obtain ⟨i',l,hl,h'⟩ := g₁.ribbon.member hu
  have hm := g₁.ribbon.where_in (i := i') hl
  rw [h'] at hm
  have hl₁ := g₁.lo.trans_le (Fin.le_def.mpr ((g₁.band.first i').trans hm.1))
  have hr₁ := (Fin.le_def.mpr (hm.2.le.trans (g₁.band.last i'))).trans g₁.hi
  have h₂ : (Placed.move s d).enters.1 < (Placed.move s d).leaves.1 := by
    obtain ⟨_,j,_,_,hj⟩ := ho
    rw [← hj]
    exact tableau_progress j
  have h₃ : (Placed.move s d).enters.1 = t₀ u' := he
  obtain ⟨l',hl'⟩ := F₇.retrieve hW ho (h₃.le.trans ((pins_strict X I).monotone hr₁))
    ((pins_strict X I hl₁).trans_le (h₃.ge.trans h₂.le))
  obtain ⟨k,hk⟩ := F₇.roster.cover _ (Paths.uses j₀ l') _ _ hl'
  obtain ⟨l₀,hl₀⟩ := F₇.ticket k
  have hj : crew F₇.words k = j₀ := (F₇.paths.shared 𝚀 _ _ _ _ (hl₀.symm.trans hk)).1
  obtain ⟨a',b',hab,ha,hb⟩ := (F₇.roster.fires k).tags
  rw [hk,hl'] at hab
  obtain ⟨rfl,rfl⟩ := Placed.move.inj hab
  have hv : slotOf F₇.words k = d₁ i' :=
    ha.touched hb F₇.scan.layout (.inl ⟨u',he,g₁.ribbon.inside i' hm.1 hm.2⟩)
  have hz : F₇.words j₀ (d₁ i') ≠ none := by rw [← hj,← hv]; exact k.property
  let l₁ : Steps 𝚗 := ⟨i',hz⟩
  have heq : 𝚜 l₁ = k := Subtype.ext (Prod.ext hj.symm hv.symm)
  exact mem_image.mpr ⟨l₁,mem_univ _,by rw [Fleet.jumpAt,heq,hk,hl']⟩

end AH.Census.Group
