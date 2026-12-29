module

public import Pairing.RideCalls
public import Pairing.RideSampled

/-! # Exact serial observations and spatial separation in a band of bins -/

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
local notation "𝙸" => (assignedTimes F₇.times j₀)
local notation "𝚄" => (F₇.place u)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚋" => (fun b => Bin.first (D (d₁ b)))
local notation "𝚎" => (F₇.place u₁)
local notation "𝚏" => (F₇.place u₂)
local notation "𝚐" => (fun j => F₇.words j ∘ d₁)
local notation "𝚑" => (fun j => site δ 𝚋 (𝚎 j) (F₇.words j ∘ d₁))
local notation "𝚒" => (subslots d₁ 𝙸)
local notation "𝚕" => (Passage.location 𝚊 δ (𝚎 j₀) (𝙶 ∘ d₁) 𝚒)
local notation "𝚗" => (𝙶 ∘ d₁)

structure Serial (D : B → Bin n) (d₁ : V → B) (S₁ : Finset (Coord n)) (L : ℕ)
    (a₁ a₂ u₁ u₂ : Fin (side n)) : Prop where
  band : CutBand D d₁ u₁ u₂
  ribbon : Ribbon S₁ (D ∘ d₁) L
  lo : a₁ < u₁
  order : u₁ ≤ u₂
  hi : u₂ ≤ a₂

variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)
include g₁

theorem Fleet.shift (hl : u₁ ≤ u) (hr : u ≤ u₂) : 𝚄 j₀ = 𝚕 u :=
  g₁.band.locate F₇.ribbon hl hr

theorem Fleet.total : 𝚎 j₀ + Heat.dest δ 𝚗 = 𝚏 j₀ :=
  g₁.band.end_at F₇.ribbon g₁.ribbon g₁.order

theorem Fleet.coarse (k : ℕ) : Function.Injective (fun j => 𝚑 j k) := by
  obtain ⟨i',hl,hr,hk⟩ := g₁.band.sample (δ := δ) F₇.ribbon g₁.ribbon g₁.order k
  intro j j' he
  have hj (l) : 𝚑 l k = F₇.place i' l :=
    hk _ _ (assignedTimes F₇.times l)
  exact F₇.no_overlap (g₁.lo.trans_le hl) (hr.trans g₁.hi) ((hj j).symm.trans (he.trans (hj j')))

omit g₁ in
theorem Fleet.one {b' : B} (hi : F₇.words i₁ b' ≠ none) (hj : F₇.words i₂ b' ≠ none) :
    i₁ = i₂ := by
  let z₁ : MarkSlot F₇.words := ⟨(i₁,b'),hi⟩
  let z₂ : MarkSlot F₇.words := ⟨(i₂,b'),hj⟩
  have he : z₁ = z₂ := F₇.roster.distinct F₇.scan rfl
  exact congrArg (crew F₇.words) he

theorem Fleet.free (hne : i₁ ≠ i₂) :
    Passage.clear δ 𝚋 (𝚎 i₁) (𝚎 i₂) (𝚐 i₁) (𝚐 i₂) :=
  ⟨fun k => (F₇.coarse g₁ k).ne hne,fun _ hi hj => (hne (F₇.one hi hj)).elim⟩

end AH.Census.Group
