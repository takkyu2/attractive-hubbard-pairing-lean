module

public import Pairing.StageRead
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating the lengths of live windows over their active stages -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {X J : Type} (T : Record X (side n)) (b : Bin n)
  (R : Tape n J) (j k : J) (h : ℕ) (v : Coord n)

def runsAt (i : ℕ) := active T (stages b R j k i)

def meter :=
  ∑ i ∈ choices b R j k h, if v ∈ runsAt T b R j k i then
    ((runsAt T b R j k i).card : ℝ) else 0

theorem meter_nn : 0 ≤ meter T b R j k h v := sum_nonneg fun _ _ => by split <;> simp

theorem meter_total (t β : ℝ) :
    (dt (side n)*β*t)^2 * ∑ v ∈ b.indices, meter T b R j k h v = liveMass T b R j k t β h := by
  unfold liveMass meter
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hs : runsAt T b R j k i ⊆ b.indices := by
    intro u hu
    obtain ⟨l,r,l',r',hw,he,_⟩ := choice_iff.mp hi
    have ht := (mem_filter.mp hu).1
    rw [← he,hw.stages_eq] at ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact b.slot_mem (mem_range.mp (mem_filter.mp ha).1)
  rw [← sum_filter,show (b.indices.filter fun x => x ∈ runsAt T b R j k i) =
     runsAt T b R j k i by ext x; simp [and_iff_right_of_imp (show x ∈ runsAt T b R j k i →
       x ∈ b.indices from fun h => hs h)],sum_const,nsmul_eq_mul,liveAmplitude,runsAt]
  ring

variable {T b R j k h v} {i i' : ℕ}

theorem runs_unique (hi : i ∈ choices b R j k h) (hj : i' ∈ choices b R j k h)
    (hu : v ∈ runsAt T b R j k i) (hv : v ∈ runsAt T b R j k i') :
    i = i' := by
  obtain ⟨l,r,l',r',hw,rfl,_⟩ := choice_iff.mp hi
  obtain ⟨a,d,a',d',hy,rfl,_⟩ := choice_iff.mp hj
  have hu' := (mem_filter.mp hu).1
  have hv' := (mem_filter.mp hv).1
  rw [hw.stages_eq] at hu'
  rw [hy.stages_eq] at hv'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu'
  obtain ⟨y,hy',he⟩ := mem_image.mp hv'
  obtain ⟨hx,h₁,h₂,h₃,h₄⟩ := mem_filter.mp hx
  obtain ⟨hz,h₅,h₆,h₇,h₈⟩ := mem_filter.mp hy'
  obtain rfl := b.injective (mem_range.mp hz) (mem_range.mp hx) he
  obtain ⟨rfl,rfl⟩ := hw.a.unique (i := y-1) hy.a (by omega) (by omega) (by omega) (by omega)
  obtain ⟨rfl,rfl⟩ := hw.d.unique (i := y-1) hy.d (by omega) (by omega) (by omega) (by omega)
  rfl

theorem meter_eq (hi : i ∈ choices b R j k h) (hu : v ∈ runsAt T b R j k i) :
    meter T b R j k h v = (runsAt T b R j k i).card := by
  rw [meter,sum_eq_single_of_mem i hi,ite_eq_left hu]
  exact fun z hz he => ite_eq_right fun hv => he (runs_unique hz hi hv hu)

end AH.Census.Group
