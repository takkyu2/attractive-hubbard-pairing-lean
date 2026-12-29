module

public import Pairing.BinElection

/-! # Unassigned candidates are retained with their entire coarse itinerary -/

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
local notation "𝓡" => BinTrip δ d d' F F' p
local notation "𝓖" => BinTrip δ d d' G G' p
local notation "𝓣" => TripPeel δ d d' F F' G G' p α γ q tr Z

variable {P Q : X → X → Option Bool → Trip X B C I → Prop} {mode : Option Bool}

variable {a : X × X × (ℕ → X) × (ℕ → X)}

abbrev Itinerary (X : Type) := X × X × (ℕ → X) × (ℕ → X)

def itinerary (δ : I → X) (d : B → ℕ) (d' : C → ℕ)
    (x y : X) (v : Trip X B C I) : Itinerary X :=
  (x,y,site δ d x v.2.2.1,site δ d' v.2.1 v.2.2.2)

def projections (δ : I → X) (d : B → ℕ) (d' : C → ℕ)
    (F : B → X → Bool → Prop) (F' : C → X → Bool → Prop) (p : Bool → X)
    (P : X → X → Option Bool → Trip X B C I → Prop) (mode : Option Bool) : Set (Itinerary X) :=
  {a | ∃ x y s v, BinTrip δ d d' F F' p x y s v ∧ P x y s v ∧
    (s = none ∨ s = mode) ∧ a = itinerary δ d d' x y v}

local notation "𝓒₁" => projections δ d d' F F' p P mode

local notation "𝓒₂" => projections δ d d' G G' p Q none

local notation "𝓘₁" => (fun i => itinerary δ d d' (α i) (γ i) (tr i))

theorem BinTrip.same_itinerary (h : 𝓡 x y s v) (g : 𝓡 x' y' s' v') (hp : Injective p)
    (hx : x = x') : itinerary δ d d' x y v = itinerary δ d d' x' y' v' := by
  obtain ⟨_,hy,_,hr⟩ := h.same g hp hx
  exact Prod.ext hx (Prod.ext hy (Prod.ext (funext (h.early.same_at g.early hx))
    (funext (h.late.same_at g.late hr))))

theorem TripPeel.remainder (h : 𝓣) (hp : Injective p) (hg : gateUsed q Z mode)
    (hs : ∀ i ∈ Z, P (α i) (γ i) (q i) (tr i))
    (he : ∀ x y v, 𝓖 x y none v → (P x y none v ↔ Q x y none v)) :
    𝓒₁ = (𝓘₁ '' (Z : Set ι)) ∪ 𝓒₂ := by
  ext a
  constructor
  · rintro ⟨x,y,s,v,ha,hx,hk,rfl⟩
    by_cases hm : ∃ i ∈ Z, x = α i
    · obtain ⟨i,hi,hi'⟩ := hm
      exact .inl ⟨i,hi,((ha.same_itinerary (h.rows i hi) hp hi')).symm⟩
    have hl : s = none := by
      cases s with
      | none => rfl
      | some z =>
        obtain ⟨i,hi,hq⟩ := (hg z).mpr (hk.resolve_left (by simp)).symm
        exact (hm ⟨_,hi,h.open_row ha hi hq⟩).elim
    subst s
    have hb := h.remove ha (fun i hi h₁ => hm ⟨i,hi,h₁⟩)
    exact .inr ⟨x,y,none,v,hb,(he x y v hb).mp hx,.inl rfl,rfl⟩
  rintro (⟨i,hi,rfl⟩|⟨x,y,s,v,ha,hx,hk,rfl⟩)
  · refine ⟨_,_,_,_,h.rows i hi,hs i hi,?_,rfl⟩
    cases hq : q i with
    | none => exact Or.inl rfl
    | some z => exact Or.inr ((hg z).mp ⟨_,hi,hq⟩).symm
  obtain rfl := hk.elim id id
  exact ⟨x,y,none,v,h.install ha,(he x y v ha).mpr hx,.inl rfl,rfl⟩

end AH.Census.Group.Heat.Motion.Passage
