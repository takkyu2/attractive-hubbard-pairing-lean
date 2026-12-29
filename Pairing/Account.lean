module

public import Pairing.Allocation
import Mathlib.Tactic.Ring

/-! # Integrating the time readouts gives the sums over static blocks -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "ℕ₀" => side n
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T

variable {v : Coord n} {p q : Bool} {a a' d d' : Strip X I (side n)}

local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L

local notation "𝒵" => allocated e I F c S D T L

variable (e I F c S D T L j k v)

theorem live_formula :
    liveAt e I F c S T L j v =
      ∑ z ∈ 𝒵 j true, if v ∈ schedule T z.val then (1:ℝ) else 0 := by
  unfold liveAt
  split
  · rename_i hh
    obtain ⟨a,ha⟩ := hh
    obtain ⟨hz,hv⟩ := ha.assigned D
    rw [sum_eq_single_of_mem _ hz,ite_eq_left hv]
    exact fun w hw he => ite_eq_right fun hv' => he (scheduled_unique hw hz hv' hv)
  rename_i hn
  symm
  refine sum_eq_zero fun z hz => ite_eq_right fun hv => hn ?_
  obtain ⟨a,_,ha⟩ := allocated_iff.mp ⟨hz,hv⟩
  exact ⟨a,ha⟩

theorem strength_formula :
    strength e I F c S T L j k v =
      ∑ z ∈ 𝒵 j false, ∑ w ∈ 𝒵 k true, if v ∈ schedule T z.val ∩ schedule T w.val then
        ((schedule T z.val ∩ schedule T w.val).card : ℝ) else 0 := by
  by_cases hh : ∃ a d : Strip X I (side n), Resides e F c S T L j false v a ∧
      Resides e F c S T L k true v d
  · obtain ⟨a,d,ha,hd⟩ := hh
    obtain ⟨hz,hv⟩ := ha.assigned D
    obtain ⟨hw,hu⟩ := hd.assigned D
    rw [ha.eval hd,sum_eq_single_of_mem _ hz]
    · rw [sum_eq_single_of_mem _ hw,ite_eq_left (mem_inter.mpr ⟨hv,hu⟩)]
      · exact congrArg Nat.cast (common_size T a d false true).symm
      intro w hw' he
      exact ite_eq_right fun hwv => he (scheduled_unique hw' hw (mem_inter.mp hwv).2 hu)
    intro z hz' he
    exact sum_eq_zero fun w _ => ite_eq_right fun hzv =>
      he (scheduled_unique hz' hz (mem_inter.mp hzv).1 hv)
  rw [strength,dite_eq_right hh]
  symm
  refine sum_eq_zero fun z hz => sum_eq_zero fun w hw => ite_eq_right fun hv => hh ?_
  obtain ⟨a,_,ha⟩ := allocated_iff.mp ⟨hz,(mem_inter.mp hv).1⟩
  obtain ⟨d,_,hd⟩ := allocated_iff.mp ⟨hw,(mem_inter.mp hv).2⟩
  exact ⟨a,d,ha,hd⟩

theorem point_account :
    ∑ v ∈ S, liveAt e I F c S T L j v =
      ∑ z ∈ 𝒵 j true, ((schedule T z.val).card : ℝ) := by
  simp_rw [live_formula (I := I) (e := e) (F := F) (c := c) (S := S) (D := D) (T := T) (j := j) (L := L)]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have hh : S.filter (fun v => v ∈ schedule T z.val) = schedule T z.val := by
    ext; simp [and_iff_right_of_imp (fun hv => schedule_subset z hv)]
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul,mul_one]

theorem pair_account :
    ∑ v ∈ S, strength e I F c S T L j k v =
      ∑ z ∈ 𝒵 j false, ∑ w ∈ 𝒵 k true,
        ((schedule T z.val ∩ schedule T w.val).card : ℝ)^2 := by
  simp_rw [strength_formula (I := I) (e := e) (F := F) (c := c) (S := S) (D := D) (T := T) (j := j) (k := k) (L := L)]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have hh : S.filter (fun v => v ∈ schedule T z.val ∩ schedule T w.val) =
      schedule T z.val ∩ schedule T w.val := by
    ext x
    rw [mem_filter,and_iff_right_of_imp (fun hv => schedule_subset z (mem_inter.mp hv).1)]
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul,sq]

end AH.Census.Group
