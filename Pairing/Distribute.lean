module

public import Pairing.Account

/-! # Recovering the spatial sums from each interval exactly once -/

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

def assign (p : Bool) (f : X → ℝ) : Block X I n → ℝ
  | .quiet a q => if q = p then f a.site else 0
  | .move _ _ => 0

variable [Fintype J]

theorem assign_one (p : Bool) (z : 𝒟) (f : X → ℝ) :
    ∑ j ∈ sites F c, (if booked (e j) p z.val then f (e j) else 0) = assign p f z.val := by
  obtain ⟨z,hz⟩ := z
  cases z with
  | move a d => simp [booked,assign]
  | quiet a q =>
    obtain ⟨j,hj,he⟩ := hz.2.1
    have hh : j ∈ sites F c := mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [sum_eq_single_of_mem _ hh]
    · simp only [quiet_booked,he,and_true,assign]
    intro k _ hn
    rw [ite_eq_right]
    exact fun hk => hn (e.injective (((quiet_booked.mp hk).2).symm.trans he.symm))

theorem assign_sum (p : Bool) (f : 𝒟 → X → ℝ) :
    ∑ j ∈ sites F c, ∑ z ∈ 𝒵 j p, f z (e j) =
      ∑ z : 𝒟, assign p (f z) z.val := by
  simp only [allocated,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => assign_one p z (f z)

theorem assign_both (f : 𝒟 → 𝒟 → X → X → ℝ) :
    ∑ j ∈ sites F c, ∑ k ∈ sites F c, ∑ z ∈ 𝒵 j false, ∑ w ∈ 𝒵 k true, f z w (e j) (e k) =
      ∑ z : 𝒟, ∑ w : 𝒟, assign false
        (fun x => assign true (f z w x) w.val) z.val := by
  have hh (j : J) :
      ∑ k ∈ sites F c, ∑ z ∈ 𝒵 j false, ∑ w ∈ 𝒵 k true, f z w (e j) (e k) =
      ∑ z ∈ 𝒵 j false, ∑ w : 𝒟, assign true (f z w (e j)) w.val := by
    rw [sum_comm]
    exact sum_congr rfl fun z _ => assign_sum true (fun w => f z w (e j))
  simp_rw [hh]
  rw [assign_sum false (fun z x => ∑ w : 𝒟, assign true (f z w x) w.val)]
  refine sum_congr rfl fun z _ => ?_
  cases hz : z.val with
  | quiet a p => cases p <;> simp [assign]
  | move s d => simp [assign]

variable (e I F c S D T L)

theorem sum_time :
    ∑ j ∈ sites F c, ∑ v ∈ S, liveAt e I F c S T L j v =
      ∑ z : 𝒟, diagonalTime I T z.val := by
  simp_rw [point_account (I := I) (e := e) (F := F) (c := c) (S := S) (T := T) (D := D) (L := L)]
  rw [assign_sum true (fun z : 𝒟 => fun _ : X => ((schedule T z.val).card:ℝ))]
  apply sum_congr rfl
  intro z _
  cases z.val with
  | quiet a p =>
    cases p <;> simp [assign,schedule,diagonalTime,card_image_of_injective _ (Wire.zIndex n).injective]
  | move s d => rfl

theorem sum_contact (δ : I → X) :
    ∑ j ∈ sites F c, ∑ k ∈ sites F c,
      (if nextTo δ (e j) (e k) then ∑ v ∈ S, strength e I F c S T L j k v else 0) =
      ∑ z : 𝒟, ∑ w : 𝒟, contact δ T z.val w.val := by
  simp_rw [pair_account (I := I) (e := e) (F := F) (c := c) (S := S) (T := T) (D := D) (L := L)]
  simp only [ite_sum_zero]
  rw [assign_both (fun z w : 𝒟 => fun x y =>
    if nextTo δ x y then ((schedule T z.val ∩ schedule T w.val).card:ℝ)^2 else 0)]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro w _
  cases z.val with
  | move s d => simp [assign,contact]
  | quiet a p =>
    cases w.val with
    | move s d => cases p <;> simp [assign,contact]
    | quiet d q => cases p <;> cases q <;> simp [assign,contact,common_size]

end AH.Census.Group
