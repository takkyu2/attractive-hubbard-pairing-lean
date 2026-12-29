module

public import Pairing.RawErase

/-! # Reading all candidate endpoints after removing only a subfamily -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

open Pulse Fibre Fibre.Lane
variable {X I B C ι Y : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C]
    {n L : ℕ} {δ : I → X} {x y : X} {T T' : Record X (side n)}
    {G : Finset (Strip X I (side n))} {base : Finset (Block X I n)}
    {b : B} {A : B → Bin n} {A' : C → Bin n} {S S' : Finset (Coord n)}
    {τ : Traffic B X} {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {u v w : Fin (side n)} {p q : Bool} {s : Strip X I (side n)}
    {α : ι → X} {γ : Y → X} {ports : Socket ι Y (Strip X I (side n))} {mid : Bool → X}
    {φ : Node X I (side n) → ℝ} {t U μ β : ℝ}
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
variable {r : Route X I A A'} {D : Finset X} {tag : Option Bool}
    {rows : ι → Route X I A A'} {s₁ : ι → Option Bool} {β₁ : ι → X}
    {S₁ S₂ : Finset (Coord n)}

variable {D₀ D₁ : Set (Itinerary X)} {f : ℕ → X} {test : PinTest X I B C} {mode : Option Bool}
local notation "𝓐₀" => rawList A A' δ mid test
local notation "𝓝" => rawExterior A A' δ mid test
local notation "𝔗" => (fun i => itinerary δ (first A) (first A') (α i) (β₁ i) (Sigma.fst (rows i)))
local notation "𝔄" => (𝔗 '' (Z : Set ι))

abbrev RawKey (X : Type) (n : ℕ) := Set X × Set X × Record X (side n)

def poolKey (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (mid : Bool → X)
    (test : PinTest X I B C) (T : Record X (side n)) (E F : Set X) : RawKey X n :=
  let d := rawExterior A A' δ mid test none T
  (E ∪ d.1,F ∪ d.2.1,d.2.2)

theorem rawCode_split
    (hs : 𝓐₀ mode T = 𝔄 ∪ 𝓐₀ none T') (ht : wipe A A' 𝔄 T = T') :
    𝓝 mode T = poolKey A A' δ mid test T' (α '' (Z : Set ι)) (β₁ '' (Z : Set ι)) := by
  unfold poolKey rawExterior rawCode
  rw [hs,wipe_union,ht,Set.image_union,Set.image_union,Set.image_image,Set.image_image]
  rfl

omit [Fintype X] [AddCommGroup X] in
theorem all_values (α : ι → X) [Fintype ι] :
    α '' (↑(univ : Finset ι) : Set ι) = Set.range α := by simp

omit [Fintype X] [AddCommGroup X] in
theorem all_picked (γ : Y → X) (e : ι ≃ Y) [Fintype ι] :
    (fun i => γ (e i)) '' (↑(univ : Finset ι) : Set ι) = Set.range γ := by
  rw [all_values]
  exact Set.ext fun y => ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩,
    fun ⟨j,hj⟩ => ⟨e.symm j,by simpa using hj⟩⟩

end AH.Census.Group.Heat.Motion.Passage
