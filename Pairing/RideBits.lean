module

public import Pairing.RideCopy
public import Pairing.RoadReflect

/-! # The two measured bits for a single real path in each bin -/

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
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚋" => (fun b => Bin.first (D (d₁ b)))
local notation "𝚎" => (F₇.place u₁)
local notation "𝚒" => (subslots d₁ 𝙸)
local notation "𝚓" => (site δ 𝚋 (𝚎 j₀) (𝙶 ∘ d₁))
local notation "𝚕" => (Passage.location 𝚊 δ (𝚎 j₀) (𝙶 ∘ d₁) 𝚒)
local notation "𝚙" => (𝚊 b₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}
local notation "𝗮" => (Bin.stage 𝚙)
local notation "𝗯" => (Bin.first 𝚙)
local notation "𝗱" => (Lead T 𝚙 x)
local notation "𝗲" => (Tail T 𝚙 x)
local notation "𝗳" => (F₇.place (𝗮 l₁))
local notation "𝗵" => (𝚓 𝗯)
local notation "𝗶" => (𝚓 (𝗯+1))
local notation "𝘀" => (Bin.len 𝚙)

omit F₇ [Fintype V] [Fintype I] [Fintype X] [AddCommGroup X] [Fintype B] in
theorem last_measured (hi : l₁ < 𝘀) (hp : T (𝗮 l₁) = some (x,p)) :
    ∃ l p', l < 𝘀 ∧ T (𝗮 l) = some (x,p') ∧ 𝗲 l := by
  let E := (range 𝘀).filter fun i => ∃ q, T (𝗮 i) = some (x,q)
  have hE : E.Nonempty := ⟨l₁,mem_filter.mpr ⟨mem_range.mpr hi,p,hp⟩⟩
  obtain ⟨h₁,p',hp'⟩ := mem_filter.mp (max'_mem E hE)
  exact ⟨_,p',mem_range.mp h₁,hp',fun k q hk hq =>
    le_max' E k (mem_filter.mpr ⟨mem_range.mpr hk,q,hq⟩)⟩

omit [Fintype V] in
theorem Fleet.measured (hx : x ∈ W) :
    ∃ l p', l < 𝘀 ∧ T (𝗮 l) = some (x,p') ∧ 𝗱 l :=
  first_read (A := D) (b := d₁ b₁) (j := Parcel.home W) (c' := (⟨x,hx⟩ : ↥W))
    (F₇.ribbon.fill.1.sub _) (F₇.ribbon.long _) (F₇.scan.read.pins _) rfl

include g₁
theorem Fleet.bin_place (hl : l₁ < 𝘀) :
    𝗳 j₀ = 𝚕 (𝗮 l₁) := by
  have ha := g₁.ribbon.where_in (i := b₁) hl
  exact F₇.shift g₁ (Fin.le_def.mpr ((g₁.band.first b₁).trans ha.1))
    (Fin.le_def.mpr (ha.2.le.trans (g₁.band.last b₁)))

theorem Fleet.bit_left (hl : l₁ < 𝘀) (hd : 𝗱 l₁) :
    𝗳 j₀ = x ↔ 𝗵 = x := by
  have hp := (F₇.copied (j₀ := j₀) (t := 0) (β := 0) g₁).read_first g₁.ribbon hl hd
  rw [F₇.bin_place g₁ hl]
  simpa [Wire.pin,eq_comm] using (iff_of_eq (congrArg (· ≠ 0) hp))

theorem Fleet.bit_right (hl : l₁ < 𝘀) (hd : 𝗲 l₁) :
    𝗳 j₀ = x ↔ 𝗶 = x := by
  have hp := (F₇.copied (j₀ := j₀) (t := 0) (β := 0) g₁).read_last g₁.ribbon hl hd
  rw [F₇.bin_place g₁ hl]
  simpa [Wire.pin,eq_comm] using (iff_of_eq (congrArg (· ≠ 0) hp))

end AH.Census.Group
