module

public import Pairing.ScanIdent
public import Pairing.ScanMuted

/-! # Selecting the interior cohort from the finite scan -/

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
local notation "𝘅" => (deepSite δ Y₁)

variable {trip : Trip X V W₀ I} {it : Itinerary X} {test : PinTest X I V W₀}
    {pool : Set (Itinerary X)} {Y₀ : X → Prop}
local notation "𝗗" => (Passage.itinerary δ (first 𝚊) (first 𝞐))
local notation "𝗙" => (fun j => 𝗗 (F₇.place v₁ j) (F₇.place v₂ j) (Sigma.fst (F₇.pathway d₁ d₂ j)))
local notation "𝗚" => (rawList 𝚊 𝞐 δ p₀ test none T)
local notation "𝗟" => (fun (a : Itinerary X) k => Prod.fst (Prod.snd (Prod.snd a)) k)
local notation "𝗠" => (fun (a : Itinerary X) k => Prod.snd (Prod.snd (Prod.snd a)) k)

variable {chosen : Finset ι}

local notation "𝗮" => (fun (a : Itinerary X) x => Prod.fst a = x ∨ Prod.fst (Prod.snd a) = x ∨ (∃ k, 𝗟 a k = x ∨ 𝗠 a k = x))

def Fleet.chosenRows (v₁ v₂ : Fin (side n)) (d₁ : V → B) (d₂ : W₀ → B)
    (pool : Set (Itinerary X)) : Finset ι :=
  univ.filter fun j =>
    let a := Passage.itinerary δ (first (D ∘ d₁)) (first (D ∘ d₂))
      (F₇.place v₁ j) (F₇.place v₂ j) (F₇.pathway d₁ d₂ j).1
    a ∈ pool ∧ ∀ k, 𝘅 (𝗟 a k) ∧ 𝘅 (𝗠 a k)

local notation "𝗰" => (F₇.chosenRows v₁ v₂ d₁ d₂ pool)

local notation "𝗲" => (F₇.chosenRows v₁ v₂ d₁ d₂ 𝗚)

theorem Fleet.chosen_spec : j₀ ∈ 𝗰 ↔ 𝗙 j₀ ∈ pool ∧ (fun a => ∀ k, 𝘅 (𝗟 a k) ∧ 𝘅 (𝗠 a k)) (𝗙 j₀) := by
  simp only [Fleet.chosenRows,mem_filter,mem_univ,true_and]

include g₂ g₃ in
theorem Fleet.chosen_cover [Nonempty V] (hy : Y₁ ⊆ Y) (hz : Y ⊆ W)
    (hx : (fun x => ∀ a ∈ 𝗚, 𝗮 a x → (fun a => ∀ k, 𝘅 (𝗟 a k) ∧ 𝘅 (𝗠 a k)) a) x) : (fun x => ∀ it ∈ 𝗚, 𝗮 it x → ∃ j ∈ 𝗲, 𝗙 j = it) x := by
  intro it hi ht
  have hd := hx it hi ht
  obtain ⟨a,b,s',r,hh,hh',hs,rfl⟩ := hi
  have hs' : s' = none := hs.elim id id
  subst s'
  obtain ⟨j,hj⟩ := F₇.identify g₂ g₃ hy hz hh hd
  refine ⟨j,F₇.chosen_spec.mpr ?_,hj⟩
  rw [hj]
  exact ⟨⟨a,b,none,r,hh,hh',.inl rfl,rfl⟩,hd⟩

end AH.Census.Group
