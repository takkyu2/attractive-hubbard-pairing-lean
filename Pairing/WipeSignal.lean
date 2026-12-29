module

public import Pairing.WipeUniform

/-! # Erasing a full bin cannot create a variation in its endpoint signals -/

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
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
variable {D₀ : Set (Itinerary X)} {V : X → Prop} {c : C}
local notation "𝓧" => wipe A A' D₀ T
local notation "𝓨" => rawAt A A' D₀
variable {P₁ : Type} {B₁ : P₁ → Bin n} {z₀ : P₁}
local notation "𝓜" => StepMask B₁ 𝓨
local notation "𝓦" => (recorded I T B₁)
local notation "𝓩" => (recorded I 𝓧 B₁)

theorem trace_slot (I : Type) [Fintype I] (hp : T u = some (x,p)) :
    traceBits I T (pinSlot X I u,x) = bit p := by
  exact (pinned_trace _ _ _ ((fine_some I T).mpr ⟨u,rfl,hp⟩)).symm

omit [Fintype C] [Fintype B] in
theorem wipe_slot (hp : T u = some (x,p)) :
    traceBits I 𝓧 (π₀ u,x) = if 𝓨 u x then 0 else traceBits I T (π₀ u,x) := by
  have h : 𝓧 u = some (x,if 𝓨 u x then false else p) := by simp [wipe,hp]
  rw [trace_slot I h,trace_slot I hp]
  by_cases ha : 𝓨 u x <;> simp [bit,ha]

omit [Fintype C] [Fintype B] in
theorem rawAt.off (h : ∀ a, a < (B₁ z₀).len → 𝓨 ((B₁ z₀).stage a) x) (p : Bool) :
    ¬𝓩 z₀ x p := by
  rw [flags_pinned (T := T) wipe_clock pinned_trace]
  rintro ⟨a,ha,⟨q,hq⟩,_,hn⟩
  exact hn ((wipe_slot hq).trans (ite_eq_left (h a ha)))

omit [Fintype C] [Fintype B] in
theorem rawAt.retained (h : ∀ a, a < (B₁ z₀).len → ¬𝓨 ((B₁ z₀).stage a) x) :
    𝓩 z₀ x = 𝓦 z₀ x := by
  rw [flags_pinned (T := T) wipe_clock pinned_trace]
  apply flags_congr
  intro a p ha hp
  exact (wipe_slot hp).trans (ite_eq_right (h a ha))

omit [Fintype C] [Fintype B] in
theorem StepMask.no_new (h : 𝓜) (hv : varies (𝓩 z₀) x) :
    varies (𝓦 z₀) x ∧ ∀ a, a < (B₁ z₀).len → ¬𝓨 ((B₁ z₀).stage a) x := by
  have hn (a) (ha : a < (B₁ z₀).len) (he : 𝓨 ((B₁ z₀).stage a) x) : False := by
    have hh := rawAt.off (I := I) (T := T) (fun j hj => h z₀ x a j ha hj he)
    exact hv (iff_of_false (hh _) (hh _))
  refine ⟨?_,hn⟩
  unfold varies at hv
  rw [rawAt.retained hn] at hv
  exact hv

end AH.Census.Group.Heat.Motion.Passage
