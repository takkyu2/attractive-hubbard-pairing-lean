module

public import Pairing.WipeShadow

/-! # A covered path is isolated from the remaining endpoint signals -/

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
variable {D₀ : Set (Itinerary X)} {V : X → Prop} {c : C}
local notation "𝓧" => wipe A A' D₀ T
local notation "𝓨" => rawAt A A' D₀
variable {P₁ : Type} {B₁ : P₁ → Bin n} {z₀ : P₁}
local notation "𝓜" => StepMask B₁ 𝓨
local notation "𝓦" => (recorded I T B₁)
local notation "𝓩" => (recorded I 𝓧 B₁)
variable [Fintype P₁] {z : Word P₁ I}
local notation "𝙑" => site δ (first B₁) x z

omit [Fintype B] [Fintype C] in
theorem StepMask.isolate (h : 𝓜) (hs : Simple δ) (hd : Injective (first B₁))
    (hp : BinPath δ (first B₁) 𝓦 x z) (hz : ∀ u y, atPosition B₁ 𝙑 u y → 𝓨 u y) :
    ShadowFree δ (first B₁) 𝓩 x z := by
  apply hp.shadow hs hd (fun _ _ hv => (h.no_new hv).1)
  intro b k hk p
  exact rawAt.off (fun a ha => hz _ _ ⟨b,a,ha,rfl,k,hk,rfl⟩) p

variable {f : Itinerary X}

omit [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C] in
theorem rawAt.start (h : f ∈ D₀) (ha : atPosition A f.2.2.1 u x) :
    𝓨 u x := ⟨_,h,.inl ha⟩

omit [Fintype X] [Fintype I] [AddCommGroup X] [Fintype B] [Fintype C] in
theorem rawAt.finish (h : f ∈ D₀) (ha : atPosition A' f.2.2.2 u x) :
    𝓨 u x := ⟨_,h,.inr ha⟩

end AH.Census.Group.Heat.Motion.Passage
