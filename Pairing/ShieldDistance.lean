module

public import Pairing.ShieldCore
public import Pairing.HeatMetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contract the lattice distance to that of the coarse cells -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "a₀" => M.a i l

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

omit [Fintype X]
variable (hm : Veil.Measure ρ) (hs : (∀ x y, nextTo δ x y → ρ (π x) (π y) ≤ 1))
include hm hs

omit [Fintype I] in
theorem along_axis (i : I) (x : X) (n : ℕ) : ρ (π x) (π (x+n • δ i)) ≤ n := by
  induction n with
  | zero => simp [hm.self]
  | succ n ih =>
    rw [succ_nsmul,← add_assoc]
    exact (hm.tri _ _ _).trans (Nat.add_le_add ih (hs _ _ ⟨((_,i),false),rfl,rfl⟩))

omit [Fintype I] in
theorem along_int (i : I) (x : X) (a : ℤ) : ρ (π x) (π (x+a • δ i)) ≤ a.natAbs := by
  cases a with
  | ofNat n => simpa using along_axis hm hs i x n
  | negSucc n =>
    rw [hm.symm]
    change ρ (π (x + Int.negSucc n • δ i)) (π x) ≤ n+1
    have he : Int.negSucc n = -((n+1:ℕ):ℤ) := by omega
    rw [he,neg_smul,natCast_zsmul]
    simpa only [add_assoc,neg_add_cancel,add_zero] using
      along_axis hm hs i (x + -((n+1) • δ i)) (n+1)

omit [Fintype I] in
theorem along_all (Z₀ : Finset I) (d : I → ℤ) (x : X) :
    ρ (π x) (π (x + ∑ i ∈ Z₀, d i • δ i)) ≤ ∑ i ∈ Z₀, (d i).natAbs := by
  induction Z₀ using Finset.induction_on with
  | empty => simp [hm.self]
  | @insert i Z₀ hi ih =>
    rw [sum_insert hi,sum_insert hi,add_comm (d i • δ i),← add_assoc,add_comm (d i).natAbs]
    exact (hm.tri _ _ _).trans (Nat.add_le_add ih (along_int hm hs _ _ _))

theorem metric_bound (grid₀ : Spectral.Grid δ (side l₀)) (x y : X) :
    ρ (π x) (π y) ≤ Beacon.separation grid₀ x y := by
  choose d hd ha using fun i => Heat.nearest (Wire.height grid₀ i (y-x))
  have h : (∑ i, d i • δ i) = y-x := by
    apply grid₀.lay.symm.injective
    rw [map_sum]
    funext j
    rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ _)]
    · rw [map_zsmul,← grid₀.along,grid₀.lay.symm_apply_apply,Pi.smul_apply]
      simpa [Spectral.axis,zsmul_eq_mul,Wire.height] using hd j
    intro i _ hij
    rw [map_zsmul,← grid₀.along,grid₀.lay.symm_apply_apply,Pi.smul_apply]
    simp [Spectral.axis,Ne.symm hij]
  have ht := along_all hm hs univ d x
  rw [h,add_comm x,sub_add_cancel] at ht
  exact ht.trans_eq (sum_congr rfl fun i _ => ha i)

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
