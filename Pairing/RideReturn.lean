module

public import Pairing.RidePathway

/-! # The observed two-band route puts back exactly the suppressed pin label -/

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
local notation "𝙺" => (q₀ j₀)
local notation "𝚄" => (F₇.place u)
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}
local notation "𝝝" => (pinSlot X I u)

variable (hW : ∀ x ∈ Y, innerSite δ W x) (hR : ∀ j, j ∈ Set.range f₁ ↔ q₀ j ∉ E)

variable {d₂ : W₀ → B} {S₂ : Finset (Coord n)} {p₀ : Bool → X}
    (g₂ : Serial D d₁ S₁ L a₁ a₂ v₁ v) (g₃ : Serial D d₂ S₂ L a₁ a₂ v v₂)
    (e₁ : Within X I S₁ (pinSlot X I v₁) (pinSlot X I v))
    (e₂ : Within X I S₂ (pinSlot X I v) (pinSlot X I v₂))
local notation "𝞑" => (F₇.place v₁ j₀)
local notation "𝞔" => (F₇.pathway d₁ d₂ j₀)
local notation "𝞚" => (Follows S₁ S₂ δ 𝞑 𝞔)
local notation "𝞛" => (Inked δ S D T L v v₁ v₂ 𝙺)

include g₂ g₃ e₁ e₂

theorem Fleet.trail (hp : 𝞚 φ) (hl : v₁ ≤ u) (hr : u < v₂) :
    φ (𝝝,x) = Wire.pin (𝚄 j₀) x := by
  rcases lt_or_ge u v with he|he
  · rw [hp.first _ _ ((e₁.exacts u).mpr ⟨(pins_strict X I).monotone hl,
      pins_strict X I he⟩),F₇.shift g₂ hl he.le]
    rfl
  rw [hp.last _ _ ((e₂.exacts u).mpr ⟨(pins_strict X I).monotone he,
    pins_strict X I hr⟩),F₇.shift g₃ he hr.le]
  rfl

include hW in
theorem Fleet.reinsert (hp : 𝞚 φ) (ht : T v₂ = none) : 𝞛 φ := by
  intro τ' x' p' hx
  obtain ⟨u',rfl,hu⟩ := (fine_some I _).mp hx
  have hn : u' ≠ v₂ := by rintro rfl; rw [ht] at hu; contradiction
  by_cases he : v₁ ≤ u' ∧ u' < v₂
  · have h₁ := g₂.lo.trans_le he.1
    have h₂ := he.2.le.trans g₃.hi
    have hz : labelledAt δ S D T L v (t₀ u',x') 𝙺 ↔ x' = F₇.place u' j₀ :=
      ⟨fun h => (F₇.retrieve_pin hW h₁ h₂ h).symm,
        fun h => F₇.pin_owner hW h₁ h₂ hx h.symm⟩
    rw [F₇.trail g₂ g₃ e₁ e₂ hp he.1 he.2,ink]
    simp only [(pins_strict X I).monotone he.1,(pins_strict X I).monotone he.2.le,
      true_and,hz,Wire.pin]
  have hm : Wire.zIndex n u' ∉ S₁ ∪ S₂ := by
    simp only [mem_union,e₁.exacts,e₂.exacts,(pins_strict X I).le_iff_le,
      (pins_strict X I).lt_iff_lt]
    have := g₂.order
    have := g₃.order
    omega
  rw [hp.outside _ _ (fun h => hm (mem_union_left _ h))
    (fun h => hm (mem_union_right _ h)),ink]
  exact (ite_eq_right fun h => he ⟨(pins_strict X I).le_iff_le.mp h.1,
    lt_of_le_of_ne ((pins_strict X I).le_iff_le.mp h.2.1) hn⟩).symm

end AH.Census.Group
