module

public import Pairing.ScanRecord

/-! # Every pin on both endpoints agrees with the individual timed word -/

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
local notation "𝚗" => (𝙶 ∘ d₁)

open Function
variable (g₁ : Serial D d₁ S₁ L a₁ a₂ u₁ u₂)

variable {J : Type} {f₁ : J → ι} {φ : Node X I (side n) → ℝ}
    {V₁ V₂ : X → Prop} {G₁ : Finset (Block X I n)} {l₁ : ℕ}

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable (hW : ∀ x ∈ Y, innerSite δ W x) (hR : ∀ j, j ∈ Set.range f₁ ↔ q₀ j ∉ E)

variable {d₂ : W₀ → B} {S₂ : Finset (Coord n)} {p₀ : Bool → X}
    (g₂ : Serial D d₁ S₁ L a₁ a₂ v₁ v) (g₃ : Serial D d₂ S₂ L a₁ a₂ v v₂)
    (e₁ : Within X I S₁ (pinSlot X I v₁) (pinSlot X I v))
    (e₂ : Within X I S₂ (pinSlot X I v) (pinSlot X I v₂))

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}

variable {f₂ : J ↪ ι}
local notation "𝚋" => (fun b => Bin.first (D (d₁ b)))
local notation "𝚎" => (F₇.place u₁)
local notation "𝚐" => (fun j => F₇.words j ∘ d₁)
local notation "𝚑" => (fun j => site δ 𝚋 (𝚎 j) (𝚐 j))
local notation "𝚓" => (𝚑 j₀)
local notation "𝚒" => (subslots d₁ (assignedTimes F₇.times j₀))
local notation "𝚕" => (Passage.location 𝚊 δ (𝚎 j₀) 𝚗 𝚒)
local notation "𝗹" => (traceBits I T)
local notation "𝗾" => (rowPins 𝚊 δ T (𝚎 j₀) 𝚗 = soloPins 𝚊 δ T (𝚎 j₀) 𝚗 𝚒)

include g₁
theorem Fleet.row_pins (hx : (∀ x, V₁ x → innerSite δ Y₁ x)) (hy : Y₁ ⊆ Y)
    (hv : ∀ k, V₁ (𝚓 k)) : 𝗾 := by
  have h₀ : paint I T 𝗹 = T := unique_record (fun _ _ => Iff.rfl) pinned_trace
  refine (congrArg (fun R => rowPins 𝚊 δ R (𝚎 j₀) 𝚗) h₀.symm).trans ?_
  apply solo_pins_eq
  intro b k a p hk ha ht
  have h₁ := g₁.ribbon.where_in (i := b) ha
  have hl := Fin.le_def.mpr ((g₁.band.first b).trans h₁.1)
  have hr := Fin.le_def.mpr (h₁.2.le.trans (g₁.band.last b))
  have hp := (fine_some I T).mpr (show ∃ j, pinSlot X I j = pinSlot X I ((𝚊 b).stage a) ∧
    T j = some (𝚓 k,p) from ⟨_,rfl,ht⟩)
  have h₃ := F₇.full_pins g₁ hx hy _ _ _ hl hr (hv k) hp
  have he : 𝗹 (pinSlot X I ((𝚊 b).stage a),𝚓 k) ≠ 0 ↔ 𝚕 ((𝚊 b).stage a) = 𝚓 k := by
    rw [h₃]
    constructor
    · rintro ⟨j,hj⟩
      change F₇.place _ j = _ at hj
      rw [F₇.bin_place g₁ ha] at hj
      by_cases he : j₀ = j
      · subst j; exact hj
      obtain ⟨l,hl,he'⟩ := spot_in (x := 𝚎 j) (δ := δ) g₁.ribbon
        (subslots d₁ (assignedTimes F₇.times j)) h₁.1 h₁.2
      exact ((F₇.free g₁ he).several (rank_first g₁.ribbon) hk hl (hj.symm.trans he')).elim
    intro he
    exact ⟨j₀,(F₇.bin_place g₁ ha).trans he⟩
  change 𝗹 (pinSlot X I ((𝚊 b).stage a),𝚓 k) = Wire.pin (𝚕 ((𝚊 b).stage a)) (𝚓 k)
  rw [← pinned_trace _ _ _ hp] at he ⊢
  rw [Wire.pin,@eq_comm X (𝚓 k) _,← he]
  cases p <;> simp [bit]

end AH.Census.Group
