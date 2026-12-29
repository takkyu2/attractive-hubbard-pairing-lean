module

public import Pairing.TakenStrength
import Mathlib.Tactic.Positivity

/-! # Allocating the contacts of erased paths to their visited sites in each bin -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {K L h : ℕ} {t U μ β η : ℝ}
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
local notation "𝒵" => allocated e I F c S D T L

variable {E : Finset (Deck e I F c S D T L)} {Z : B → Finset X}

def Visits (E : Finset (Deck e I F c S D T L)) (Z : B → Finset X) : Prop :=
  ∀ i, ∀ z ∈ E, ∀ a, z.val = .quiet a true →
    ∀ v ∈ (D i).indices, v ∈ schedule T z.val → a.site ∈ Z i

theorem Visits.absent (h : Visits E Z) {i : B} {v : Coord n} (hv : v ∈ (D i).indices)
    (hn : e k ∉ Z i) : taken E j k v = 0 := by
  refine sum_eq_zero fun z _ => sum_eq_zero fun w hw => ?_
  by_cases he : w ∈ E
  · rw [ite_eq_left he]
    apply ite_eq_right
    intro hs
    obtain ⟨a,ha,hk⟩ := (mem_filter.mp hw).2
    rw [← hk] at hn
    exact hn (h _ _ he _ ha v hv (mem_inter.mp hs).2)
  exact ite_eq_right he

variable [Fintype B] [Fintype J]

omit [Fintype J] in
theorem Visits.pair (h : Visits E Z) (hf : fills S D) (δ : I → X) (t β : ℝ) (j k : J) :
    (dt (side n)*β*t)^2 * (if nextTo δ (e j) (e k) then ∑ v ∈ S, taken E j k v else 0) ≤
    ∑ i, if e k ∈ Z i then
      (if nextTo δ (e j) (e k) then measured e I F c S T L j k t β (D i) else 0) else 0 := by
  by_cases ha : nextTo δ (e j) (e k)
  · rw [ite_eq_left ha,← hf.sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [ite_eq_left ha]
    by_cases hk : e k ∈ Z i
    · rw [ite_eq_left hk,measured]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => taken_le E j k v) (sq_nonneg _)
    rw [ite_eq_right hk,sum_eq_zero (fun _ hv => h.absent hv hk),mul_zero]
  simp [ha]

def siteContact (e : J ↪ X) (δ : I → X) (F : J → C) (c : C)
    (S : Finset (Coord n)) (T : Record X (side n)) (L : ℕ) (t β : ℝ)
    (b : Bin n) (k : J) :=
  ∑ j ∈ sites F c, if nextTo δ (e j) (e k) then
    measured e I F c S T L j k t β b else 0

theorem Visits.aggregate (h : Visits E Z) (hf : fills S D) (δ : I → X) (t β : ℝ) :
    (dt (side n)*β*t)^2 * removedContact δ T 𝒜 E ≤
      ∑ i, ∑ k ∈ (sites F c).filter (fun k => e k ∈ Z i),
        siteContact e δ F c S T L t β (D i) k := by
  rw [← taken_eq E δ,sum_comm,mul_sum]
  conv_rhs => simp only [sum_filter,siteContact,ite_sum_zero]
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum,sum_comm (s := univ)]
  exact sum_le_sum fun j _ => h.pair hf δ t β j k

end AH.Census.Group
