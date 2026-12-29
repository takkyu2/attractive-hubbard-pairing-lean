module

public import Pairing.RideReport

/-! # The retained paths reflect the reconstructed traffic and every removed path is permitted -/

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
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)
local notation "𝚋" => (fun b => Bin.first (D (d₁ b)))
local notation "𝚎" => (F₇.place u₁)
local notation "𝚐" => (fun j => F₇.words j ∘ d₁)
local notation "𝚓" => (site δ 𝚋 (𝚎 j₀) (𝙶 ∘ d₁))
local notation "𝚗" => (𝙶 ∘ d₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}
local notation "𝗷" => (𝚎 ∘ f₁)
local notation "𝗸" => (𝚐 ∘ f₁)
local notation "𝗺" => (F₇.Painted u₁ u₂ φ V₁ f₁)
local notation "𝗼" => (ContinuousPin T 𝚊 φ V₁)
local notation "𝗾" => (Road δ T 𝚊 φ G₁ V₂)
local notation "𝗿" => (Traffic.reflects 𝗾 δ 𝚋 V₁ 𝗷 𝗸)

local notation "𝘃" => (visibleMoves δ S D T L G₁)
local notation "𝘄" => (F₇.Retained d₁ G₁ f₁)
local notation "𝘅" => (deepSite δ Y₁)
local notation "𝘆" => (Set.range f₁)
local notation "𝘇" => (Traffic.allowed 𝗾 δ 𝚋 (𝚎 j₀) 𝚗)

include g₁

theorem Fleet.roads (h₀ : 𝘃) (h₁ : 𝘄) (h₂ : ∀ x, V₁ x → 𝘅 x) (hy : Y₁ ⊆ W)
    (hφ : 𝗺) (hv : ∀ x, V₁ x → V₂ x) :
    𝗼 ∧ 𝗿 := by
  have hg (x) (hx : V₁ x) : x ∈ W := hy (h₂ x hx _ (.inl rfl)).1
  exact ⟨F₇.continuous g₁ hφ hg,(F₇.readings g₁ hφ hg).reflect g₁.ribbon
    (F₇.records g₁ h₀ h₁ h₂ hy) hv⟩

theorem Fleet.permitted (hr : 𝗿) (hn : j₀ ∉ 𝘆)
    (hx : ∀ k, V₁ (𝚓 k)) (he : ∀ b, 𝚗 b ≠ none → b ∉ edgeTimes 𝚋) :
    𝘇 := by
  constructor
  · intro k
    by_contra! ht
    obtain ⟨j,hj⟩ := hr.1 k _ (hx k) (by simpa using ht)
    exact hn ⟨j,F₇.coarse g₁ k hj⟩
  intro b hb k _ hw
  rcases hr.2 b _ (hx k) hw with ⟨j,hj⟩|h'
  · exact hn ⟨j,F₇.one (i₁ := f₁ j) (b' := d₁ b) hj hb⟩
  exact he b hb h'

omit g₁ in
theorem Fleet.retained (hd : ∀ j, j ∉ 𝘆 → Disjoint (F₇.pieces d₁ j) G₁) :
    𝘄 := by
  rintro ⟨⟨j,b⟩,hb⟩ ⟨c,hc⟩ hm
  change d₁ c = b at hc
  subst b
  change F₇.words j (d₁ c) ≠ none at hb
  let l : Steps (F₇.words j ∘ d₁) := ⟨c,hb⟩
  exact of_not_not fun hn =>
    disjoint_left.mp (hd j hn) (mem_image.mpr ⟨l,mem_univ _,rfl⟩) hm

end AH.Census.Group
