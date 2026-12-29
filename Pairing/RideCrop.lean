module

public import Pairing.RideConvoy

/-! # Close a spatial restriction of the interval stock under the original moves -/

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

variable {E : Finset X} {S₀ : Finset (Coord n)} {v₁ v₂ : Fin (side n)}
    {τ : Stamp (side n) (Sweep.width X I)} {σ₀ : Node X I (side n)}

variable {κ : Type} [Fintype κ] {ρ : κ ↪ X}
  {layer : κ → Node X I (side n) → ℝ}

variable {parts : κ → Finset (Block X I n)}

open Pulse

open Fibre Fibre.Lane Heat.Motion.Passage
variable {Ω : Type} [Fintype Ω] {r : κ ≃ Ω} {G₀ : Finset (Strip X I (side n))}
    {C₀ : Socket κ Ω (Strip X I (side n))} {D₀ : Socket κ Ω (Node X I (side n))}

variable {t U μ β η : ℝ} {Q : Block X I n}
local notation "𝝾" => (guardStock δ S D T L t U μ β)
local notation "𝝿" => (staticPool δ S D T L v S₀ E)

variable {α : κ → X} {γ : Ω → X} {p₀ : Bool → X}

variable {V V' : Type} [Fintype V] [Fintype V'] {d₁ : V → B} {d₂ : V' → B}
  {S₁ S₂ : Finset (Coord n)}

variable {j₁ : κ}

variable {z₇ : κ → X}

variable {Y₅ : X → Prop} {Y₁ : Finset (Strip X I (side n))}

def closeStock (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (t U μ β : ℝ) (Y₅ : X → Prop) :=
  (guardStock δ S D T L t U μ β).filter fun s =>
    Y₅ s.site ∨ ∃ P ∈ movePool δ S D T L, P.leg s ∧ ∃ d, P.leg d ∧ Y₅ d.site

local notation "𝞷" => (closeStock δ S D T L t U μ β Y₅)

theorem closeStock.sub : 𝞷 ⊆ 𝝾 := filter_subset ..

theorem closeStock.mem (hs : s ∈ 𝝾) (hy : Y₅ s.site) : s ∈ 𝞷 :=
  mem_filter.mpr ⟨hs,.inl hy⟩

theorem closeStock.keep : retained 𝞷 𝝿 := by
  intro P' hp s' hs hl d' hd
  have hn := staticPool.sub hp
  refine mem_filter.mpr ⟨guardStock.keep _ hp _ (closeStock.sub hs) hl _ hd,.inr ⟨P',hn,hd,?_⟩⟩
  rcases (mem_filter.mp hs).2 with hy|⟨Q',hq,hq',he⟩
  · exact ⟨_,hl,hy⟩
  rwa [(movePool.mem.mp hn).1.unique_leg (movePool.mem.mp hq).1 hl hq']

theorem closeStock.reach (hs : s ∈ 𝞷) :
    Y₅ s.site ∨ ∃ x, Y₅ x ∧ (nextTo δ x s.site ∨ nextTo δ s.site x) := by
  rcases (mem_filter.mp hs).2 with hy|⟨P',hp,hp',d',hd,hy⟩
  · exact .inl hy
  have hn := (movePool.common hp).2
  cases P' with
  | quiet a =>
    obtain rfl := hp'
    obtain rfl := hd
    exact .inl hy
  | move a b =>
    rcases hp' with rfl|rfl <;> rcases hd with rfl|rfl
    · exact .inl hy
    · exact .inr ⟨_,hy,.inr hn⟩
    · exact .inr ⟨_,hy,.inl hn⟩
    exact .inl hy

end AH.Census.Group
