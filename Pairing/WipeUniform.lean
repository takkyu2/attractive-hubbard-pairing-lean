module

public import Pairing.PinReplay

/-! # A path mask is constant through every bin of each band -/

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
local notation "𝓔" => Ribbon S A L
variable {Z : Finset ι} {layer : ι → Node X I (side n) → ℝ} {words : ι → Word B I}
    {i j : ι} {k l a : ℕ} {word : Word B I}
variable {D₀ : Set (Itinerary X)} {V : X → Prop} {c : C}
local notation "𝓨" => rawAt A A' D₀

def StepMask (A : B → Bin n) (P : Fin (side n) → X → Prop) :=
  ∀ b x i j, i < (A b).len → j < (A b).len →
    P ((A b).stage i) x → P ((A b).stage j) x

local notation "𝓜" => StepMask A 𝓨

local notation "𝓝" => StepMask A' 𝓨

variable {f : ℕ → X}
omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem atPosition.step (h : 𝓔) : StepMask A (atPosition A f) := by
  rintro b x i j hi hj ⟨b',l,hl,he,k,hk,hx⟩
  have hb : b' = b := by
    by_contra hn
    have ht := congrArg (Wire.zIndex n) he
    simp only [Bin.stage,Equiv.apply_symm_apply] at ht
    exact disjoint_left.mp (h.fill.1.dis _ _ hn) ((A b').slot_mem hl) (ht.symm ▸ (A b).slot_mem hi)
  subst b'
  exact ⟨b,j,hj,rfl,k,hk,hx⟩

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem atPosition.inside (h : 𝓔) (ha : atPosition A f u x) : Wire.zIndex n u ∈ S := by
  obtain ⟨b,i,hi,rfl,_⟩ := ha
  exact h.sub hi

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem rawAt.uniform (h : 𝓔) (g : Ribbon S' A' L) (hd : Disjoint S S') :
    𝓜 ∧ 𝓝 := by
  constructor
  · rintro b x i j hi hj ⟨a,ha,h₀|h₀⟩
    · exact ⟨a,ha,.inl (atPosition.step h b _ i j hi hj h₀)⟩
    exact (disjoint_left.mp hd (h.sub hi) (atPosition.inside g h₀)).elim
  rintro c x i j hi hj ⟨a,ha,h₀|h₀⟩
  · exact (disjoint_left.mp hd (atPosition.inside h h₀) (g.sub hi)).elim
  exact ⟨a,ha,.inr (atPosition.step g c _ i j hi hj h₀)⟩

end AH.Census.Group.Heat.Motion.Passage
