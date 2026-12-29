module

public import Pairing.FreePath
public import Pairing.SectionPin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From stationary sections to all four conditions at a forced cut -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
local notation "𝒵" => allocated e I F c S D T L

variable [Fintype B] {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}
  {u w : Stamp (side n) (Sweep.width X I)}

local notation "E₁" => Paths.used v

variable [Fintype J] {ν H D₀ R : ℝ} {M : ℕ}
open Wick.Clock.ArrayCore Wick.Clock.Strands
local notation "d₀" => Fintype.card I
local notation "k₀" => Fintype.card ι
local notation "Y" => dilate t U
local notation "τ₀" => (β*scale t U)
local notation "b₀" => (dt (side n)*τ₀)
local notation "Δ" => (duration S τ₀)
local notation "l₀" => Paths.start v
local notation "r₀" => Paths.finish v
local notation "V" => retained (I := I) (N := side n) 𝒜 E₁
local notation "W" => marks 𝒜 E₁ r₀
local notation "s₁" => lastSpan 𝒜 r₀
local notation "d₁" => firstSpan 𝒜 l₀
local notation "T₂" => toggle W T
local notation "C₁" => Rewire.blocks 𝒜 (finePins I T₂) V s₁ d₁

variable {α₁ α₂ : B} {a₁ a₂ z₀ : Fin (side n)} {s d : Strip X I (side n)}
  {p : Bool}
local notation "t₀" => (pinSlot X I)
local notation "t₁" => (Sweep.tick (Sweep.width X I))
variable {z₁ z₂ : ι → Fin (side n)} {x y : ι → X}
local notation "u₁" => (t₀ a₁)
local notation "w₁" => (t₀ a₂)

omit [Fintype J] in
theorem Scan.terminals (g : Scan e δ F c S D T K L h)
    (hs : ∀ i, Straight (D i))
    (r₁ : Station e F c S D T L α₁ a₁) (r₂ : Station e F c S D T L α₂ a₂)
    (h₀ : α₁ ≠ α₂) (hz₁ : ∀ j, spare T a₁ (z₁ j)) (hz₂ : ∀ j, spare T a₂ (z₂ j))
    (p₁ : Paths 𝒜 u₁ m v)
    (hw₁ : ∀ j, (𝒜 (r₀ j)).enters.1 ≤ w₁ ∧ w₁ < (𝒜 (r₀ j)).leaves.1)
    (h₁ : ∀ j, (𝒜 (l₀ j)).enters.2 = x j)
    (h₂ : ∀ j, (𝒜 (r₀ j)).leaves.2 = y j) :
    ClearCuts δ T 𝒜 V s₁ d₁ ∧
    (∀ j, (track T (s₁ j)).card + (track T (d₁ j)).card ≤ 4*L) ∧
    (∀ j, ∃ b, (s₁ j).pos b = (t₁ (z₂ j), y j)) ∧
    (∀ j, ∃ b, (d₁ j).pos b = (t₁ (z₁ j), x j)) := by
  have hleft (j : ι) : localSpan T (D α₁) L (d₁ j) ∧
      ∃ b, (d₁ j).pos b = (t₁ (z₁ j), x j) := by
    obtain ⟨s,he,hl,hr⟩ := p₁.first j
    have ha : availableBlock e F c S D T L (𝒜 (v j 0)) := (v j 0).property
    have he' := h₁ j
    rw [Paths.start,he] at he'
    rw [he] at ha
    rw [firstSpan,Paths.start,he,← he']
    exact ⟨r₁.brief g (hs _) ha.1 ha.2 hl hr,through ha.1 hl hr (hz₁ j)⟩
  have hright (j : ι) : localSpan T (D α₂) L (s₁ j) ∧
      ∃ b, (s₁ j).pos b = (t₁ (z₂ j), y j) := by
    obtain ⟨s,he⟩ := p₁.last j
    have ha : availableBlock e F c S D T L (𝒜 (r₀ j)) := (r₀ j).property
    have he' := h₂ j
    obtain ⟨hl,hr⟩ := hw₁ j
    change 𝒜 (r₀ j) = _ at he
    rw [he] at ha he' hl hr
    rw [lastSpan,he,← he']
    exact ⟨r₂.brief g (hs _) ha.1 ha.2 hl hr,through ha.1 hl hr (hz₂ j)⟩
  have hj (i j : ι) : Disjoint (track T (s₁ i)) (track T (d₁ j)) := by
    exact disjoint_left.mpr fun _ hu hv => disjoint_left.mp (g.layout.dis _ _ (Ne.symm h₀))
      ((hright i).1.1 _ hu) ((hleft j).1.1 _ hv)
  refine ⟨⟨fun i => hj i i,fun i j _ _ _ => hj i j,?_⟩,?_,
    fun j => (hright j).2,fun j => (hleft j).2⟩
  · intro k _ s d he i
    have ha : availableBlock e F c S D T L (𝒜 k) := k.property
    rw [he] at ha
    obtain ⟨b,hb,hb'⟩ := ha
    exact ⟨fun _ _ _ => (r₁.exclude g (hleft i).1 hb).symm,
      fun _ _ _ => r₂.exclude g (hright i).1 hb'⟩
  intro i
  exact (Nat.add_le_add (hright i).1.2 (hleft i).1.2).trans (by omega)

omit [Fintype J] [Fintype B] in
theorem section_time (hT : (occupiedSteps T).card ≤ L) (hτ : 0 ≤ τ₀)
    (hm : Δ ≤ ((a₂.val:ℝ)-a₁.val-L)*b₀ + R) :
    Δ ≤ ((age I T (w₁,0):ℝ) - age I T (u₁,0))*b₀ + R := by
  have he : a₂.val ≤ age I T (w₁,0) + L := (age_stamp I T a₂ 0).2.trans
    (Nat.add_le_add_left hT _)
  have he' : (a₂.val:ℝ) ≤ age I T (w₁,0) + (L:ℝ) := by exact_mod_cast he
  have hh : (age I T (u₁,0):ℝ) ≤ a₁.val := by exact_mod_cast (age_stamp I T a₁ 0).1
  exact hm.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (by linarith only [he',hh]) (by unfold dt; positivity)) _)

end AH.Census.Group
