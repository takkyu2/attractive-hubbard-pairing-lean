module

public import Pairing.ScanCrew
public import Pairing.WipeSignal

/-! # The pin mask and the label deletion give identical data at all locally scanned pins -/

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
include F₇

variable {d₁ : V → B} {u₁ u₂ : Fin (side n)} {S₁ : Finset (Coord n)}
  {i₁ i₂ : ι} {b₁ : V}
local notation "𝚊" => (D ∘ d₁)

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
local notation "𝞐" => (D ∘ d₂)

open Pulse Fibre Fibre.Lane
variable {κ Ω : Type} {r : κ ≃ Ω} {r₁ : κ}
  {parts : κ → Finset (Block X I n)} {α : κ → X} {γ : Ω → X}

variable {f₂ : J ↪ ι}

variable {trip : Trip X V W₀ I} {it : Itinerary X} {test : PinTest X I V W₀}
    {pool : Set (Itinerary X)} {Y₀ : X → Prop}
local notation "𝗗" => (Passage.itinerary δ (first 𝚊) (first 𝞐))
local notation "𝗙" => (fun j => 𝗗 (F₇.place v₁ j) (F₇.place v₂ j) (Sigma.fst (F₇.pathway d₁ d₂ j)))
local notation "𝗛" => (rawAt 𝚊 𝞐)
local notation "𝗟" => (fun (a : Itinerary X) k => Prod.fst (Prod.snd (Prod.snd a)) k)
local notation "𝗠" => (fun (a : Itinerary X) k => Prod.snd (Prod.snd (Prod.snd a)) k)

variable {chosen : Finset ι}
local notation "𝗣" => (chosen.image q₀)
local notation "𝗦" => (pinSlot X I u)
local notation "𝗧" => (pinSlot X I v₁)
local notation "𝗨" => (pinSlot X I v₂)
local notation "𝗩" => (atPin (finePins I T) 𝗦 x)
local notation "𝗪" => (labelledAt δ S D T L v (𝗦,x))
local notation "𝗫" => (mute δ S D T L v v₁ v₂ 𝗣)
local notation "𝗬" => (wipe 𝚊 𝞐 pool T)
local notation "𝗭" => (traceBits I 𝗬)

include g₂ g₃ e₁ e₂
omit F₇ [Fintype B] [Nonempty ↥W] [Fintype ι] in
theorem raw_period (ha : 𝗛 pool u x) : v₁ ≤ u ∧ u < v₂ := by
  obtain ⟨_,_,hl⟩ := ha
  rcases hl with ⟨b,a,ha,rfl,_⟩|⟨b,a,ha,rfl,_⟩
  · have hh := (e₁.exacts _).mp (g₂.ribbon.sub (i := b) ha)
    exact ⟨(pins_strict X I).le_iff_le.mp hh.1,
      ((pins_strict X I).lt_iff_lt.mp hh.2).trans_le g₃.order⟩
  have hh := (e₂.exacts _).mp (g₃.ribbon.sub (i := b) ha)
  exact ⟨g₂.order.trans ((pins_strict X I).le_iff_le.mp hh.1),
    (pins_strict X I).lt_iff_lt.mp hh.2⟩

include hW
theorem Fleet.muted (h₀ : (fun x => ∀ it ∈ pool, (Prod.fst it = x ∨ Prod.fst (Prod.snd it) = x ∨ (∃ k, 𝗟 it k = x ∨ 𝗠 it k = x)) → ∃ j ∈ chosen, 𝗙 j = it) x) (h₁ : (∀ j ∈ chosen, 𝗙 j ∈ pool)) (hx : innerSite δ Y₁ x) (hy : Y₁ ⊆ Y)
    (hn : T v₂ = none) (hp : T u = some (x,p)) : 𝗭 (𝗦,x) = 𝗫 (𝗦,x) := by
  rw [wipe_slot hp,mute]
  cases p
  · rw [trace_slot I hp]
    simp [bit]
  have hv : 𝗩 true := (fine_some I T).mpr ⟨u,rfl,hp⟩
  have he : 𝗛 pool u x ↔ 𝗧 ≤ 𝗦 ∧ 𝗦 ≤ 𝗨 ∧ ∃ z ∈ 𝗣, 𝗪 z := by
    rw [(pins_strict X I).le_iff_le,(pins_strict X I).le_iff_le]
    constructor
    · intro ha
      obtain ⟨hl,hr⟩ := raw_period g₂ g₃ e₁ e₂ ha
      exact ⟨hl,hr.le,(F₇.erase_iff hW g₂ g₃ e₁ e₂ h₀ h₁ hl hr hx hy hv).mp ha⟩
    rintro ⟨hl,hr,he⟩
    have hu : u ≠ v₂ := by rintro rfl; simp [hn] at hp
    exact (F₇.erase_iff hW g₂ g₃ e₁ e₂ h₀ h₁ hl (lt_of_le_of_ne hr hu) hx hy hv).mpr he
  simp only [he]

theorem Fleet.muted_gradient (h₀ : (fun x => ∀ it ∈ pool, (Prod.fst it = x ∨ Prod.fst (Prod.snd it) = x ∨ (∃ k, 𝗟 it k = x ∨ 𝗠 it k = x)) → ∃ j ∈ chosen, 𝗙 j = it) s.site) (h₁ : (∀ j ∈ chosen, 𝗙 j ∈ pool)) (hx : innerSite δ Y₁ s.site)
    (hy : Y₁ ⊆ Y) (hn : T v₂ = none) (hs : uncolored I T s) :
    Pulse.gradient 𝗭 s = Pulse.gradient 𝗫 s := by
  obtain ⟨_,_,hh⟩ := hs
  have hpin {τ p} (hp : atPin (finePins I T) τ s.site p) :
      𝗭 (τ,s.site) = 𝗫 (τ,s.site) := by
    obtain ⟨u,rfl,hu⟩ := (fine_some I T).mp hp
    exact F₇.muted hW g₂ g₃ e₁ e₂ h₀ h₁ hx hy hn hu
  exact congrArg₂ (· - ·) (hpin hh.last) (hpin hh.first)

end AH.Census.Group
