module

public import Pairing.AdjustedRead
public import Pairing.ExteriorSum
import Mathlib.Tactic.Positivity

/-! # Summing the exterior contact measure on a prescribed set of gates -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Wick.Clock GibbsTrace Records
variable {X I : Type} [Fintype X] [Fintype I]
  {δ : I → X} {t U μ β : ℝ} {i : I} {N : ℕ} {R : Record X N}
  {v w : Fin N} {s : Stamp N (width X I)}

local notation "m" => width X I
local notation "τ" => tick m

variable {S W : Finset (Fin N)} {P Q : Finset (Index X I)}
  {f g : Index X I → X} {p r : Point X I N → ℝ} {a : ℝ}

structure Contact (R : Record X N) (p : Point X I N → ℝ) (S : Finset (Fin N))
    (P : Finset (Index X I)) (f : Index X I → X) (a : ℝ) : Prop where
  nn : ∀ z, 0 ≤ p z
  cost : 0 ≤ a
  capture : ∀ z, p z ≠ 0 → p z ≤ a ∧ ∃ l ∈ P, ∃ v ∈ S, R v = none ∧ z = (gateSlot v l,f l)

def inUse (R : Record X N) (S : Finset (Fin N)) := S.filter (fun v => R v = none)

theorem Contact.integrate (hp : Contact R p S P f a) (F : Point X I N → ℝ)
    (hf : ∀ z, 0 ≤ F z) :
    ∑ z, p z * F z ≤ a * ∑ l ∈ P, ∑ v ∈ inUse R S, F (gateSlot v l,f l) := by
  let D := P ×ˢ inUse R S
  let g (q : Index X I × Fin N) := (gateSlot q.2 q.1,f q.1)
  have hg : Function.Injective g := by
    rintro ⟨l,v⟩ ⟨k,w⟩ h
    obtain ⟨rfl,rfl⟩ := gate_inj.mp (show gateSlot v l = gateSlot w k from congrArg Prod.fst h)
    rfl
  have he (z) (h : p z ≠ 0) : z ∈ D.image g := by
    obtain ⟨_,l,hl,v,hv,hr,rfl⟩ := hp.capture z h
    exact mem_image.mpr ⟨(l,v),mem_product.mpr ⟨hl,mem_filter.mpr ⟨hv,hr⟩⟩,rfl⟩
  calc
    _ = ∑ z ∈ D.image g, p z * F z := by
      symm
      apply sum_subset (subset_univ _)
      intro z _ hz
      rw [show p z = 0 from Classical.by_contradiction fun h => hz (he z h),zero_mul]
    _ ≤ ∑ z ∈ D.image g, a * F z := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (hf z)
      by_cases h : p z = 0
      · rw [h]; exact hp.cost
      exact (hp.capture z h).1
    _ = _ := by
      rw [← Finset.mul_sum,sum_image hg.injOn,sum_product]

open Wick.Patch

theorem Contact.pair (hp : Contact R p S P f a) (hr : Contact R r W Q g a)
    (G : GibbsTrace.SqR (Point X I N)) :
    tension p r (G.map abs) ≤
      ∑ j ∈ P, ∑ k ∈ Q, a^2 * ∑ v ∈ inUse R S, ∑ w ∈ inUse R W,
        |G (gateSlot w k,g k) (gateSlot v j,f j)| := by
  simp only [tension,Matrix.map_apply]
  apply (hp.integrate (fun z => ∑ y, r y * |G y z|) (fun z =>
    sum_nonneg fun y _ => mul_nonneg (hr.nn y) (abs_nonneg _))).trans
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have he := sum_le_sum (s := inUse R S) (fun v _ =>
    hr.integrate (fun y => |G y (gateSlot v j,f j)|) (fun _ => abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left he hp.cost).trans_eq ?_
  rw [← Finset.mul_sum,sum_comm,← mul_assoc,← sq,Finset.mul_sum]

end AH.Sweep
