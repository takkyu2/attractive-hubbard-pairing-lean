module

public import Pairing.RideRetrieve

/-! # Superposing all erased labels restores the entire microscopic record -/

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
local notation "𝝪" => (univ.image ρ)
local notation "𝝫" => (mute δ S D T L v v₁ v₂ 𝝪)
local notation "𝝬" => (Pulse.overlay 𝝫 layer univ)

def ink (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v v₁ v₂ : Fin (side n)) (z : X)
    (σ₀ : Node X I (side n)) : ℝ :=
  if pinSlot X I v₁ ≤ σ₀.1 ∧ σ₀.1 ≤ pinSlot X I v₂ ∧
    labelledAt δ S D T L v σ₀ z then 1 else 0

def Inked (δ : I → X) (S : Finset (Coord n)) (D : B → Bin n)
    (T : Record X (side n)) (L : ℕ) (v v₁ v₂ : Fin (side n)) (z : X)
    (φ : Node X I (side n) → ℝ) :=
  ∀ τ x p, atPin (finePins I T) τ x p →
    φ (τ,x) = ink δ S D T L v v₁ v₂ z (τ,x)

local notation "𝝩" => (ink δ S D T L v v₁ v₂)
local notation "𝝭" => (Inked δ S D T L v v₁ v₂)

theorem mute.complete :
    𝝫 σ₀ + ∑ j, 𝝩 (ρ j) σ₀ = Pulse.traceBits I T σ₀ := by
  rw [mute]
  split
  next h =>
    obtain ⟨hl,hr,z',hz',ha⟩ := h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz'
    rw [zero_add,sum_eq_single_of_mem j (mem_univ _),ink,ite_eq_left ⟨hl,hr,ha⟩,
      Pulse.traceBits,ite_eq_left ha.occupied]
    intro k _ hk
    exact ite_eq_right (fun h => hk (ρ.injective (h.2.2.unique ha)))
  next h =>
    rw [sum_eq_zero,add_zero]
    intro j _
    exact ite_eq_right (fun h' => h ⟨h'.1,h'.2.1,ρ j,mem_image_of_mem ρ (mem_univ j),h'.2.2⟩)

theorem Inked.overlay (ha : ∀ j, 𝝭 (ρ j) (layer j)) :
    Pulse.pinned I T 𝝬 ∧ Pulse.paint I T 𝝬 = T := by
  have hp : Pulse.pinned I T 𝝬 := by
    intro t x' p' ht
    rw [Pulse.overlay,sum_congr rfl (fun j _ => ha j _ _ _ ht),mute.complete]
    exact Pulse.pinned_trace _ _ _ ht
  exact ⟨hp,Pulse.unique_record (fun _ _ => Iff.rfl) hp⟩

end AH.Census.Group
