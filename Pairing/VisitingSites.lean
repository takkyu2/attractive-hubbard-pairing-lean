module

public import Pairing.StraightVisit
public import Pairing.IncomingCost
public import Pairing.Binned
import Mathlib.Tactic.Positivity

/-! # Aggregating visits without counting the pins on the worldline -/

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

variable {ι : Type} [Fintype ι] {m : ι → ℕ}
  {v : ∀ i, Fin (m i+2) → Deck e I F c S D T L}
  {u w : Stamp (side n) (Sweep.width X I)}

local notation "E₁" => Paths.used v

def visitedBy (E : Finset (Deck e I F c S D T L)) (i : B) :=
  univ.filter fun x => ∃ j ∈ E, spotted T (D i) (𝒜 j) x

theorem visitedBy_spec (E : Finset (Deck e I F c S D T L)) : Visits E (visitedBy E) := by
  intro i z hz a he x hx hx'
  rw [he] at hx'
  exact mem_filter.mpr ⟨mem_univ _,z,hz,a,he,rfl,_,(quiet_schedule T).mp hx',by
    rwa [Equiv.apply_symm_apply]⟩

variable {M : ℕ}

theorem visitedBy_width [Fintype J] (E : Finset (Deck e I F c S D T L))
    (hw : Group.width F M) (i : B) : (visitedBy E i).card ≤ M := by
  have hh : visitedBy E i ⊆ (sites F c).image e := by
    intro x hx
    obtain ⟨z,_,a,he,rfl,_⟩ := (mem_filter.mp hx).2
    have hz : availableBlock e F c S D T L (𝒜 z) := z.property
    rw [he] at hz
    obtain ⟨j,hj,hj'⟩ := hz.2.1
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hj⟩,hj'⟩
  exact (card_le_card hh).trans (card_image_le.trans (hw c))

variable (p : Paths (display e I F c S D T L) u m v)
include p

omit p [Fintype X] [Fintype I] [AddCommGroup X] in
private theorem slot_of_used {σ : Type} {v : ∀ i, Fin (m i+2) → σ} {z : σ}
    (h : z ∈ Paths.used v) : ∃ i j, v i j = z := by
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp h
  exact ⟨i,j,he⟩

theorem visitedBy_still (hf : Layout S D) {i : B} (hs : Straight (D i))
    (hc : stays F c (D i) Φ) : (visitedBy E₁ i).card ≤ Fintype.card ι := by
  let Z (j : ι) := univ.filter fun x => ∃ a, spotted T (D i) (𝒜 (v j a)) x
  have hone (j : ι) : (Z j).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,ha⟩ := (mem_filter.mp hx).2
    obtain ⟨b,hb⟩ := (mem_filter.mp hy).2
    exact visit_unique p hf hs hc ha hb
  have hsub : visitedBy E₁ i ⊆ univ.biUnion Z := by
    intro x hx
    obtain ⟨t,ht,hx⟩ := (mem_filter.mp hx).2
    obtain ⟨j,a,rfl⟩ := slot_of_used ht
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,a,hx⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simpa using (sum_le_sum (s := univ) fun j _ => hone j)

theorem visitedBy_time [Fintype B] [Fintype J] (hw : Group.width F M)
    (hp : fills S D) (hs : ∀ i, Straight (D i))
    (hk : (moving F c D Φ).card ≤ K) {τ H : ℝ} (hτ : 0 ≤ τ) (hH : 0 ≤ H)
    (hcap : ∀ i, (2:ℝ)^K * duration (D i).indices τ ≤ 2*H) :
    visitTime D (visitedBy E₁) τ ≤
      Fintype.card ι * duration S τ + M * (K * (2*H/2^K)) := by
  have h₀ (i : B) : 0 ≤ duration (D i).indices τ := by unfold duration dt; positivity
  have h₁ (i : B) :
      ((visitedBy E₁ i).card:ℝ) * duration (D i).indices τ ≤
        Fintype.card ι * duration (D i).indices τ + M * costBin F c (D i) Φ τ := by
    unfold costBin
    by_cases hh : stays F c (D i) Φ
    · rw [ite_eq_left hh,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (visitedBy_still p hp.1 (hs i) hh)) (h₀ i)
    rw [ite_eq_right hh]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (visitedBy_width E₁ hw i)) (h₀ i)).trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (h₀ i)))
  refine (sum_le_sum (s := univ) fun i _ => h₁ i).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,hp.duration]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (costs F c D Φ hk hH hcap) (Nat.cast_nonneg _))

end AH.Census.Group
