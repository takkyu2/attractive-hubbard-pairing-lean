module

public import Pairing.RideBits

/-! # Retained paths recover both samples of the painted record and all intervening pins -/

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
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚎" => (F₇.place u₁)
local notation "𝚐" => (fun j => F₇.words j ∘ d₁)
local notation "𝚙" => (𝚊 b₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}
local notation "𝗮" => (Bin.stage 𝚙)
local notation "𝗳" => (F₇.place (𝗮 l₁))
local notation "𝗷" => (𝚎 ∘ f₁)
local notation "𝗸" => (𝚐 ∘ f₁)
local notation "𝗻" => (EndBits δ T 𝚊 φ V₁ 𝗷 𝗸)
local notation "𝗼" => (ContinuousPin T 𝚊 φ V₁)
local notation "𝘀" => (Bin.len 𝚙)

def Fleet.Painted (u₁ u₂ : Fin (side n)) (φ : Node X I (side n) → ℝ)
    (V₁ : X → Prop) (f₁ : J → ι) :=
  ∀ u x p, u₁ ≤ u → u ≤ u₂ → V₁ x → atPin (finePins I T) (pinSlot X I u) x p →
    (φ (pinSlot X I u,x) ≠ 0 ↔ ∃ j, F₇.place u (f₁ j) = x)

variable (hφ : F₇.Painted u₁ u₂ φ V₁ f₁)
include g₁ hφ

theorem Fleet.contents (hx : V₁ x) (hl : l₁ < 𝘀) (hp : T (𝗮 l₁) = some (x,p)) :
    φ (t₀ (𝗮 l₁),x) ≠ 0 ↔ ∃ j, 𝗳 (f₁ j) = x := by
  have ha := g₁.ribbon.where_in (i := b₁) hl
  exact hφ _ _ p (Fin.le_def.mpr ((g₁.band.first b₁).trans ha.1))
    (Fin.le_def.mpr (ha.2.le.trans (g₁.band.last b₁))) hx
    ((fine_some I T).mpr ⟨_,rfl,hp⟩)

theorem Fleet.readings (hg : ∀ x, V₁ x → x ∈ W) : 𝗻 := by
  intro b' x' hx
  obtain ⟨l,p',hl,hp,hd⟩ := F₇.measured (d₁ := d₁) (b₁ := b') (hg _ hx)
  obtain ⟨r,q',hr,hq,ht⟩ := last_measured (D := D) (d₁ := d₁) (b₁ := b') hl hp
  constructor
  · rw [initial_signal (A := 𝚊) (b := b') hl hp hd,F₇.contents g₁ hφ hx hl hp]
    exact exists_congr fun _ => F₇.bit_left g₁ hl hd
  rw [final_signal (A := 𝚊) (b := b') hr hq ht,F₇.contents g₁ hφ hx hr hq]
  exact exists_congr fun _ => F₇.bit_right g₁ hr ht

theorem Fleet.continuous (hg : ∀ x, V₁ x → x ∈ W) : 𝗼 := by
  intro b' u' x' p' hx hl hr hp hn
  obtain ⟨j,hj⟩ := (hφ _ _ _ (Fin.le_def.mpr ((g₁.band.first b').trans hl))
    (Fin.le_def.mpr (hr.le.trans (g₁.band.last b'))) hx hp).mp hn
  rw [F₇.shift g₁ (Fin.le_def.mpr ((g₁.band.first b').trans hl))
    (Fin.le_def.mpr (hr.le.trans (g₁.band.last b')))] at hj
  obtain ⟨k,hk,he⟩ := spot_in (x := 𝚎 (f₁ j)) (δ := δ) g₁.ribbon
    (subslots d₁ (assignedTimes F₇.times (f₁ j))) hl hr
  have hdet := F₇.readings g₁ hφ hg b' x' hx
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact .inl (hdet.1.mpr ⟨j,he.symm.trans hj⟩)
  exact .inr (hdet.2.mpr ⟨j,he.symm.trans hj⟩)

end AH.Census.Group
