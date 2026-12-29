module

public import Pairing.FixedBoxes
public import Pairing.FaceSupply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the two one-time physical bounds to simultaneous readout failures across cells -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records Census.Group GibbsTrace Panel Veil QXY.Ray Filter Topology Function Spectral

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {N n m w L j r : ℕ} {δ : I → X} {t U μ β ρ p a H : ℝ} {i : I}
    {d : C → C → ℕ} {S : Finset C}

open Swarm Census.Face
variable [NeZero w] {g : Grid δ L} {U₀ : C → Finset X}
    {b : Bin n} {a₀ : Fin (side n)} {V : Finset X}
local notation "V₀" => (ρ*(4*(w:ℝ))^Fintype.card I)
local notation "D₀" => (Real.exp (-V₀/10^20))
local notation "Z₀" => samples δ t U μ β i (side n)
local notation "m₀" => ScaledMass δ t U μ β i (side n)
local notation "s₀" => readings g w t U μ β ρ i (side n)
local notation "u₀" => SpreadBoxes g w d r U₀
local notation "g₁" => Census.duration b.indices (β*scale t U) ≤ readDelay (Fintype.card I:ℝ) (ρ/10^20)

def oddBox (g : Grid δ L) (w : ℕ) [NeZero w] (ρ : ℝ) (b : Bin n)
    (a₀ : Fin (side n)) (h : Bool) (T : Record X (side n)) (z : X) :=
  (∀ y, Covers g w z y → copied b T y (present I T a₀ y)) ∧ Census.Face.abnormal g T a₀ h w ρ z

theorem ScaledMass.faces (hm : m₀) (hc : s₀) (hw : 4*w ≤ L)
    (he : side n = j+j) (hp : 0 < b.len) (ht : g₁)
    (hu : u₀) (hh : ∀ c, ((U₀ c).card:ℝ) ≤ H) (a₀ : Fin (side n)) (h : Bool) :
    UniformTest ((Z₀).law hm.positive) d r
      (fun T c => ∃ z ∈ U₀ c, oddBox g w ρ b a₀ h T z) (H*(2*8*D₀)) := by
  refine UniformTest.choices (E := fun T _ z => oddBox g w ρ b a₀ h T z)
    (by positivity) hh ?_
  intro S hs f
  by_cases hn : S.Nonempty
  · let A := univ.image (fun c : ↥S => (f c).val)
    obtain ⟨ha,hk⟩ := hu.choice hs f
    have hh' : A.Nonempty := card_pos.mp (hk.symm ▸ card_pos.mpr hn)
    apply hm.joint _ (card_pos.mpr hn) (by norm_num) (by positivity)
    have hr := readings.stocks (a₀ := a₀) g hc hh' hw ha h
      (univ.filter fun T => ∀ c : ↥S, oddBox g w ρ b a₀ h T (f c).val) rfl he hp ht
    refine le_trans (hr ?_ ?_) (le_of_eq ?_)
    · intro T hT z hz
      obtain ⟨c,_,rfl⟩ := mem_image.mp hz
      exact ((mem_filter.mp hT).2 c).1
    · intro T hT z hz
      obtain ⟨c,_,rfl⟩ := mem_image.mp hz
      exact ((mem_filter.mp hT).2 c).2
    rw [Swarm.size,show A.card = S.card from hk,← Real.exp_nat_mul]
    congr 2
    ring
  have hS : S = ∅ := not_nonempty_iff_eq_empty.mp hn
  subst S
  simp [bit,Mean.const]

end AH.Sweep.Beacon
