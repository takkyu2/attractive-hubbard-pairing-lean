module

public import Pairing.RawMask

/-! # The coarse supports alone suffice to erase the physical inserted layers -/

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
local notation "π₀" => pinSlot X I
local notation "𝓔" => Ribbon S A L
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
local notation "𝒫₁" => (fun i => site δ (fun j => Bin.first (A j)) (α i) (words i))
local notation "𝒲" => site δ (fun j => Bin.first (A j)) x word
local notation "𝒪" => overlay φ layer Z
local notation "𝒱" => VisibleBand δ T S A L φ τ α words layer Z
variable {r : Route X I A A'} {D : Finset X} {tag : Option Bool}
    {rows : ι → Route X I A A'} {s₁ : ι → Option Bool} {β₁ : ι → X}
    {S₁ S₂ : Finset (Coord n)}

variable {D₀ D₁ : Set (Itinerary X)} {f : ℕ → X} {test : PinTest X I B C} {mode : Option Bool}
local notation "𝔗" => (fun i => itinerary δ (first A) (first A') (α i) (β₁ i) (Sigma.fst (rows i)))
local notation "𝔄" => (𝔗 '' (Z : Set ι))
local notation "𝓑₀" => rawAt A A'

theorem VisibleBand.background_empty (h : 𝒱) (hi : i ∈ Z)
    (ha : atPosition A (𝒫₁ i) u x) (hp : T u = some (x,p)) : φ (π₀ u,x) = 0 := by
  obtain ⟨b,a,hl,rfl,k,hk,rfl⟩ := ha
  exact h.background.endpoint h.band (h.places i hi) hk hl hp

omit [Fintype X] [Fintype I] in
theorem atPosition_location (r : 𝓔) (z : Slots A word) (hu : Wire.zIndex n u ∈ S) :
    atPosition A 𝒲 u (location A δ x word z u) := by
  obtain ⟨b,a,ha,rfl⟩ := r.member hu
  have hh := r.where_in (i := b) ha
  obtain ⟨k,hk,he⟩ := spot_in (δ := δ) (x := x) r z hh.1 hh.2
  exact ⟨b,a,ha,rfl,k,hk,he.symm⟩

theorem Follows.on_path (h : Follows S₁ S₂ δ x r φ)
    (h₁ : Ribbon S₁ A L) (h₂ : Ribbon S₂ A' L)
    (hn : φ (π₀ u,y) ≠ 0) :
    atPosition A (site δ (Passage.first A) x r.1.2.2.1) u y ∨
    atPosition A' (site δ (Passage.first A') r.1.2.1 r.1.2.2.2) u y := by
  by_cases h₀ : Wire.zIndex n u ∈ S₁
  · rw [h.first _ _ h₀,wire_nonzero] at hn
    subst y
    exact .inl (atPosition_location h₁ _ h₀)
  by_cases h₀' : Wire.zIndex n u ∈ S₂
  · rw [h.last _ _ h₀',wire_nonzero] at hn
    subst y
    exact .inr (atPosition_location h₂ _ h₀')
  exact (hn (h.outside _ _ h₀ h₀')).elim

variable {τ' : Traffic C X}
local notation "𝑢" => (fun i => Prod.fst (Prod.snd (Sigma.fst (rows i))))
local notation "𝑎" => (fun i => Prod.fst (Prod.snd (Prod.snd (Sigma.fst (rows i)))))
local notation "𝑏" => (fun i => Prod.snd (Prod.snd (Prod.snd (Sigma.fst (rows i)))))

theorem wipe_overlay (h : VisibleBand δ T S₁ A L φ τ α 𝑎 layer Z)
    (h' : VisibleBand δ T S₂ A' L φ τ' 𝑢 𝑏 layer Z)
    (hf : ∀ i ∈ Z, Follows S₁ S₂ δ (α i) (rows i) (layer i)) :
    wipe A A' 𝔄 (paint I T 𝒪) = paint I T φ := by
  funext u
  cases he : T u with
  | none => simp [wipe,paint,he]
  | some q =>
    obtain ⟨x,p⟩ := q
    by_cases ha : 𝓑₀ 𝔄 u x
    · have hz : φ (π₀ u,x) = 0 := by
        obtain ⟨_,⟨i,hi,rfl⟩,hv⟩ := ha
        exact hv.elim (fun hx => h.background_empty hi hx he) (fun hx => h'.background_empty hi hx he)
      simp [wipe,paint,he,ha,hz]
    have hz : 𝒪 (π₀ u,x) = φ (π₀ u,x) := by
      rw [overlay,sum_eq_zero,add_zero]
      intro i hi
      by_contra hn
      exact ha ⟨_,⟨i,hi,rfl⟩,(hf i hi).on_path h.band h'.band hn⟩
    simp [wipe,paint,he,ha,hz]

end AH.Census.Group.Heat.Motion.Passage
