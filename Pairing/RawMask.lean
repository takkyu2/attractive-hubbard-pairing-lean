module

public import Pairing.RawProjection
public import Pairing.ExteriorFull

/-! # Removing the whole bin support of candidate trajectories -/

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
local notation "𝙎" => enrolled A A' δ mid

variable {D₀ D₁ : Set (Itinerary X)} {f : ℕ → X} {test : PinTest X I B C} {mode : Option Bool}

def atPosition (A : B → Bin n) (f : ℕ → X) (u : Fin (side n)) (x : X) :=
  ∃ b i, i < (A b).len ∧ (A b).stage i = u ∧
    ∃ k ∈ ({(A b).first,(A b).first+1} : Finset ℕ), f k = x

def rawAt (A : B → Bin n) (A' : C → Bin n) (D : Set (Itinerary X))
    (u : Fin (side n)) (x : X) :=
  ∃ a ∈ D, atPosition A a.2.2.1 u x ∨ atPosition A' a.2.2.2 u x

def wipe (A : B → Bin n) (A' : C → Bin n) (D : Set (Itinerary X)) (T : Record X (side n)) :
    Record X (side n) :=
  fun u => (T u).map fun p => (p.1,if rawAt A A' D u p.1 then false else p.2)

def rawList (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (mid : Bool → X)
    (test : PinTest X I B C) (mode : Option Bool) (T : Record X (side n)) :=
  projections δ (first A) (first A') (recorded I T A) (recorded I T A') mid
    (inspect A A' δ test T) mode

def rawCode (A : B → Bin n) (A' : C → Bin n) (T : Record X (side n)) (D : Set (Itinerary X)) :=
  (Prod.fst '' D,(fun a : Itinerary X => a.2.1) '' D,wipe A A' D T)

def rawExterior (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (mid : Bool → X)
    (test : PinTest X I B C) (mode : Option Bool) (T : Record X (side n)) :=
  rawCode A A' T (rawList A A' δ mid test mode T)

local notation "𝓑₀" => rawAt A A'

local notation "𝓐₀" => rawList A A' δ mid test

omit [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C] in
theorem rawAt_union : 𝓑₀ (D₀ ∪ D₁) u x ↔ 𝓑₀ D₀ u x ∨ 𝓑₀ D₁ u x := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ha.imp (fun h₀ => ⟨a,h₀,h⟩) (fun h₁ => ⟨a,h₁,h⟩)
  rintro (⟨a,ha,h⟩|⟨a,ha,h⟩)
  · exact ⟨a,.inl ha,h⟩
  exact ⟨a,.inr ha,h⟩

omit [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C] in
theorem wipe_union : wipe A A' (D₀ ∪ D₁) T = wipe A A' D₁ (wipe A A' D₀ T) := by
  funext v
  cases he : T v with
  | none => simp [wipe,he]
  | some q =>
    obtain ⟨x,p⟩ := q
    by_cases h : 𝓑₀ D₁ v x <;> simp [wipe,he,rawAt_union,h]

theorem raw_names : x ∈ Prod.fst '' 𝓐₀ mode T ↔ 𝙎 test mode T x := by
  constructor
  · rintro ⟨a,⟨u,y,s,v,hv,hx,hk,rfl⟩,rfl⟩
    exact ⟨_,_,_,hv,hx,hk⟩
  rintro ⟨y,s,v,hv,hx,hk⟩
  exact ⟨_,⟨x,y,s,v,hv,hx,hk,rfl⟩,rfl⟩

end AH.Census.Group.Heat.Motion.Passage
