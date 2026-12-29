module

public import Pairing.BinRoster

/-! # Electing the installed names by the projections of protected physical itineraries -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {X I B C ι : Type} [AddCommGroup X] [Fintype B] [Fintype C]
  {δ : I → X} {x y x' y' : X} {p : Bool → X} {s s' : Option Bool}
  {F G H : B → X → Bool → Prop} {F' G' H' : C → X → Bool → Prop}
  {d : B → ℕ} {d' : C → ℕ} {v v' : Trip X B C I}
  {α γ : ι → X} {q : ι → Option Bool} {tr : ι → Trip X B C I} {Z : Finset ι}
local notation "𝓖" => BinTrip δ d d' G G' p
local notation "𝓣" => TripPeel δ d d' F F' G G' p α γ q tr Z

variable {P Q : X → X → Option Bool → Trip X B C I → Prop} {mode : Option Bool}

def nominees (δ : I → X) (d : B → ℕ) (d' : C → ℕ)
    (F : B → X → Bool → Prop) (F' : C → X → Bool → Prop) (p : Bool → X)
    (P : X → X → Option Bool → Trip X B C I → Prop) (mode : Option Bool) (x : X) :=
  ∃ y s v, BinTrip δ d d' F F' p x y s v ∧ P x y s v ∧ (s = none ∨ s = mode)

def gateUsed (q : ι → Option Bool) (Z : Finset ι) (mode : Option Bool) :=
  ∀ z, (∃ i ∈ Z, q i = some z) ↔ mode = some z

theorem TripPeel.exhausted [Nonempty B] (h : 𝓣)
    (hh : ∀ x, nominees δ d d' F F' p P mode x → x ∈ Z.image α)
    (hm : ∀ x y v, 𝓖 x y none v → Q x y none v → P x y none v)
    (ha : 𝓖 x y none v) (hx : Q x y none v) : False := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (hh x ⟨_,_,_,h.install ha,hm _ _ _ ha hx,.inl rfl⟩)
  exact h.avoids ha hi he.symm

theorem TripPeel.elected (h : 𝓣) (hg : gateUsed q Z mode)
    (hs : ∀ i ∈ Z, P (α i) (γ i) (q i) (tr i))
    (he : ∀ x y v, 𝓖 x y none v → P x y none v → False) :
    nominees δ d d' F F' p P mode x ↔ x ∈ Z.image α := by
  constructor
  · rintro ⟨y,s,v,ha,hx,hk⟩
    cases s with
    | none =>
      by_contra hn
      have hm : ∀ i ∈ Z, x ≠ α i := fun i hi he => hn (mem_image.mpr ⟨i,hi,he.symm⟩)
      exact he x y v (h.remove ha hm) hx
    | some z =>
      obtain ⟨i,hi,hq⟩ := (hg z).mpr (hk.resolve_left (by simp)).symm
      exact mem_image.mpr ⟨i,hi,(h.open_row ha hi hq).symm⟩
  intro hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨_,_,_,h.rows _ hi,hs _ hi,?_⟩
  cases hq : q i with
  | none => exact Or.inl rfl
  | some z => exact Or.inr ((hg z).mp ⟨_,hi,hq⟩).symm

theorem TripPeel.complete [Nonempty B] {ι₀ : Type} {α₀ γ₀ : ι₀ → X}
    {q₀ : ι₀ → Option Bool} {tr₀ : ι₀ → Trip X B C I} {Z₀ : Finset ι₀}
    (h : 𝓣) (h₀ : TripPeel δ d d' H H' G G' p α₀ γ₀ q₀ tr₀ Z₀)
    (hg : gateUsed q Z mode) (hs : ∀ i ∈ Z, P (α i) (γ i) (q i) (tr i))
    (hh : ∀ x, nominees δ d d' H H' p Q none x → x ∈ Z₀.image α₀)
    (hm : ∀ x y v, 𝓖 x y none v → P x y none v → Q x y none v) :
    nominees δ d d' F F' p P mode x ↔ x ∈ Z.image α :=
  h.elected hg hs fun _ _ _ ha hx => h₀.exhausted hh hm ha hx

end AH.Census.Group.Heat.Motion.Passage
