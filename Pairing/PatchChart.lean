module

public import Pairing.ScanTwo
public import Pairing.PatchFoundation
public import Pairing.RoadSurround

/-! # A single chart at each required site suffices for the initial data and for both roads -/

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

variable {V V' : Finset (Block X I n)} {P Q : Block X I n} {d : Strip X I (side n)}

variable {S₀ : Finset (Coord n)} {E : Finset X} {a₁ a₂ : Fin (side n)}

local notation "🅙" => (π₀ a₁)
local notation "🅚" => (π₀ a₂)
variable {u₀ : Stamp (side n) (Sweep.width X I)}

variable {W W' : X → Prop} {ψ : Strip X I (side n) → ℝ}

variable {Zone : X → Prop}

variable {v₁ v₂ : Fin (side n)}
variable {B₁ B₂ : Type} [Fintype B₁] [Fintype B₂] {d₁ : B₁ → B} {d₂ : B₂ → B}
  {S₁ S₂ : Finset (Coord n)}

variable {U₀ : RawKey X n}
local notation "🔶" => (keyFlux I v₁ v₂ U₀)
local notation "🔷" => (traceBits I (Prod.snd (Prod.snd U₀)))
local notation "🔸" => (fixedMoves δ T 🅙 🅚 🔶 Zone)
local notation "🔺" => (A ∘ d₁)
local notation "🔻" => (A ∘ d₂)
local notation "🔴" => (FamilyScans δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β 🔶 Zone)
local notation "🔁" => (Road δ T 🔺 🔷 🔸 W)
local notation "🔂" => (Road δ T 🔻 🔷 🔸 W)

def Charted (δ : I → X) (S : Finset (Coord n)) (A : B → Bin n) (T : Record X (side n))
    (L : ℕ) (v : Fin (side n)) (S₀ : Finset (Coord n)) (a₁ a₂ v₁ v₂ : Fin (side n))
    (t U μ β : ℝ) (U₀ : RawKey X n) (D₁ : B₁ → Bin n) (D₂ : B₂ → Bin n) (x : X) :=
  Nonempty (LocalScan δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β (keyFlux I v₁ v₂ U₀) x) ∧
    ∀ Z, AtSite δ T D₁ (traceBits I U₀.2.2)
      (fixedMoves δ T (pinSlot X I a₁) (pinSlot X I a₂) (keyFlux I v₁ v₂ U₀) Z) x ∧
    AtSite δ T D₂ (traceBits I U₀.2.2)
      (fixedMoves δ T (pinSlot X I a₁) (pinSlot X I a₂) (keyFlux I v₁ v₂ U₀) Z) x

local notation "🔳" => (Charted δ S A T L v S₀ a₁ a₂ v₁ v₂ t U μ β U₀ 🔺 🔻)

theorem Charted.scans (hs : Simple δ) (h : ∀ x, border δ Zone x → 🔳 x) : 🔴 :=
  ⟨hs,fun x hx => (h x hx).1⟩

theorem Charted.roads (h : ∀ x, W x → 🔳 x) (h₁ : Ribbon S₁ 🔺 L) (h₂ : Ribbon S₂ 🔻 L)
    (hc : sameClock T U₀.2.2) :
    Surroundings δ T 🔺 🔻 🔁 🔂 🔷 🔸 ∧ Exposed δ T 🔺 🔷 🔸 W ∧ Exposed δ T 🔻 🔷 🔸 W := by
  have ha (x) (hx : W x) := (h x hx).2 Zone
  have hf : physical I T 🔷 := by
    intro τ y q hp
    obtain ⟨p,hp'⟩ := (hc.pin I τ y).mp ⟨q,hp⟩
    exact pinned_trace.physical _ _ _ hp'
  refine ⟨Road.surround h₁ h₂ hf ?_,(AtSite.collect (fun x hx => (ha x hx).1)).2,
    (AtSite.collect (fun x hx => (ha x hx).2)).2⟩
  exact fun x hx => ⟨fun y => y = x,rfl,(ha x hx).1.1,(ha x hx).2.1⟩

end AH.Census.Group.Heat.Motion.Passage
