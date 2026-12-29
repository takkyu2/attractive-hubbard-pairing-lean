module

public import Pairing.PatchStatic

/-! # Restrict the reconstructed moves to the requested spatial region and close their legs -/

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

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

local notation "🅛" => (windowStrip T τ₀ τ₂)
variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}
local notation "🅠" => (signedMoves δ T τ₀ τ₂ ψ)

variable {Zone : X → Prop}

def border (δ : I → X) (Zone : X → Prop) (x : X) := ∃ y, Zone y ∧ Photo.adjacent δ y x

def fixedMoves (δ : I → X) (T : Record X (side n)) (τ₀ τ₂ : Stamp (side n) (Sweep.width X I))
    (ψ : Strip X I (side n) → ℝ) (Zone : X → Prop) :=
  (signedMoves δ T τ₀ τ₂ ψ).filter fun P => ∃ s, P.leg s ∧ Zone s.site

def fixedStock (δ : I → X) (T : Record X (side n)) (τ₀ τ₂ : Stamp (side n) (Sweep.width X I))
    (ψ : Strip X I (side n) → ℝ) (Zone : X → Prop) :=
  univ.filter fun s => (windowStrip T τ₀ τ₂ s ∧ Zone s.site) ∨
    ∃ P ∈ fixedMoves δ T τ₀ τ₂ ψ Zone, P.leg s

local notation "🅥" => (fixedMoves δ T τ₀ τ₂ ψ Zone)

local notation "🅦" => (fixedStock δ T τ₀ τ₂ ψ Zone)

local notation "🅧" => (border δ Zone)

theorem fixedMoves.sign (hp : P ∈ 🅥) : P ∈ 🅠 := (mem_filter.mp hp).1

theorem fixedMoves.pack (hp : P ∈ 🅥) (hl : P.leg s) : s ∈ 🅦 :=
  mem_filter.mpr ⟨mem_univ _,.inr ⟨P,hp,hl⟩⟩

theorem fixedMoves.near (hp : P ∈ 🅥) (hl : P.leg s) : 🅧 s.site := by
  obtain ⟨hz,d,hd,hw⟩ := mem_filter.mp hp
  have ho := (mem_filter.mp hz).2.1
  have hh := open_legs ho hd
  refine ⟨d.site,hw,?_⟩
  obtain ⟨a,b,rfl,_⟩ := ho
  rcases hl with rfl|rfl
  · exact hh.1
  exact hh.2

theorem fixedStock.inside (hs : s ∈ 🅦) : 🅛 s ∧ 🅧 s.site := by
  rcases (mem_filter.mp hs).2 with h|⟨P,hP,hl⟩
  · exact ⟨h.1,s.site,h.2,.inl rfl⟩
  exact ⟨signedMoves.window (fixedMoves.sign hP) hl,fixedMoves.near hP hl⟩

theorem fixedStock.center (hs : 🅛 s) (hx : Zone s.site) : s ∈ 🅦 :=
  mem_filter.mpr ⟨mem_univ _,.inl ⟨hs,hx⟩⟩

end AH.Census.Group.Heat.Motion.Passage
