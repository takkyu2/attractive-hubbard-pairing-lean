module

public import Pairing.MenuScan

/-! # Recovery of a microscopic record from the masked background and the chosen pins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

variable {T T' : Record X (side n)} {test : X → X → Option Bool → Route X I A A' → Prop}
    {mode : Option Bool} {t : Trip X B C I}
variable {α : ι → X} {γ : Y → X} {z : Word B I} {a : ℕ}
    {U₀ T₀ : Record X (side n)} {b : Fin (side n)} {q : Bool}
    {E₀ : Set (Itinerary X)} {k : ℕ}
local notation "𝙃" => itinerary δ (first A) (first A')
local notation "𝙅" => (fun i => 𝙃 (α i) (γ (r i)) (Sigma.fst (f₀ i)))
local notation "𝙆" => (Set.range 𝙅)
local notation "𝙇" => (site δ (first A) x z)
local notation "𝙉" => wipe A A' E₀

omit [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C] in
theorem wipe_clock : sameClock T (𝙉 T) := by
  intro u y
  cases he : T u with
  | none => simp [wipe,he]
  | some v =>
    obtain ⟨x,q⟩ := v
    by_cases h : rawAt A A' E₀ u x <;> cases q <;> simp [wipe,he,h]

omit [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C] in
theorem wipe_ext (hw : 𝙉 T = 𝙉 T')
    (he : ∀ u y q, rawAt A A' E₀ u y → T u = some (y,q) → T' u = some (y,q)) :
    T = T' := by
  funext u
  have hu := congrFun hw u
  cases ht : T u with
  | none =>
    cases ht' : T' u with
    | none => rfl
    | some v => simp [wipe,ht,ht'] at hu
  | some v =>
    obtain ⟨y,q⟩ := v
    by_cases h : rawAt A A' E₀ u y
    · exact (he u y q h ht).symm
    cases ht' : T' u with
    | none => simp [wipe,ht,ht'] at hu
    | some v =>
      obtain ⟨y',q'⟩ := v
      simp only [wipe,ht,ht',Option.map_some,Option.some.injEq,Prod.mk.injEq] at hu
      obtain ⟨rfl,hu⟩ := hu
      simpa [h] using hu

omit [Fintype X] [Fintype I] in
theorem restore_position (hp : rowPins A δ T x z = rowPins A δ T' x z)
    (ha : atPosition A 𝙇 b y) (ht : T b = some (y,q)) : T' b = some (y,q) := by
  obtain ⟨l,a,ha,rfl,k,hk,rfl⟩ := ha
  have h : rowPins A δ T x z l k a q := ⟨hk,ha,ht⟩
  rw [hp] at h
  exact h.2.2

omit [Fintype X] [Fintype I] in
theorem restore_rows (hw : wipe A A' 𝙆 T = wipe A A' 𝙆 T₀)
    (hl : ∀ i, let v := f₀ i
      rowPins A δ T (α i) v.1.2.2.1 = rowPins A δ T₀ (α i) v.1.2.2.1)
    (hr : ∀ i, let v := f₀ i
      rowPins A' δ T v.1.2.1 v.1.2.2.2 = rowPins A' δ T₀ v.1.2.1 v.1.2.2.2) :
    T = T₀ := by
  apply wipe_ext hw
  rintro u y q ⟨_,⟨i,rfl⟩,h⟩ ht
  exact h.elim (fun h₁ => restore_position (hl i) h₁ ht)
    (fun h₂ => restore_position (hr i) h₂ ht)

end Passage
end AH.Census.Group.Heat.Motion
