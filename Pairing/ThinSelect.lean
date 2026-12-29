module

public import Pairing.ThinLocal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Truncation at a starting cell and sufficient arrivals in neighboring cells -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}
variable (hp : Allowed p)

variable {Λ : Type} {ν : Mean Λ} {α : Λ → I → Bool} {π : I → C}
    {U : Ω → C → Finset I} {A : Ω → Finset I} {Y : Ω → Finset C}
local notation "Q₁" => Localized d r π U

variable {o : Ω} {c : C} {x : I → Bool} {V : Finset I}

def group (π : I → C) (V : Finset I) (x : I → Bool) (c : C) :=
  V.filter fun i => x i = true ∧ π i = c

def selected (π : I → C) (N : ℕ) (V : Finset I) (x : I → Bool) :=
  V.filter fun i => x i = true ∧ (group π V x (π i)).card ≤ N

def neighbors (d : C → C → ℕ) (r : ℕ) (π : I → C) (A : Ω → Finset I) (o : Ω) (c : C) :=
  (A o).filter fun i => d (π i) c ≤ r

local notation "S₁" => selected π N (A o) x
local notation "Q₂" => neighbors d r π A

omit [Fintype I]

theorem neighbors_local : Localized d r π Q₂ :=
  fun _ _ _ hi => (mem_filter.mp hi).2

theorem limited {W : Finset I} (h : W ⊆ selected π N V x) (c : C) :
    (W.filter fun i => π i = c).card ≤ N := by
  by_cases hh : (group π V x c).card ≤ N
  · refine (card_le_card ?_).trans hh
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hv,hx,_⟩ := mem_filter.mp (h hi)
    exact mem_filter.mpr ⟨hv,hx,he⟩
  rw [show (W.filter fun i => π i = c) = ∅ from eq_empty_of_forall_notMem fun i hi => by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact hh (he ▸ (mem_filter.mp (h hi)).2.2),card_empty]
  exact Nat.zero_le _

theorem admitted (h : Q₁) (ha : U o c ⊆ A o)
    (hh : count (Q₂ o c) x ≤ N) :
    (U o c).filter (fun i => x i) ⊆ S₁ := by
  rw [count_eq] at hh
  intro i hi
  obtain ⟨hu,hx⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨ha hu,hx,(card_le_card ?_).trans (Nat.cast_le.mp hh)⟩
  intro j hj
  obtain ⟨hm,hj',he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,he.symm ▸ h o c i hu⟩,hj'⟩

def Ready (d : C → C → ℕ) (r : ℕ) (π : I → C) (A : Ω → Finset I)
    (U : Ω → C → Finset I) (p a H : ℝ) (N : ℕ) (o : Ω) (c : C) :=
  U o c ⊆ A o ∧ 2*(H+a) ≤ p*(U o c).card ∧
    p*(neighbors d r π A o c).card + a ≤ (N:ℝ)/2

local notation "Q₃" => Ready d r π A U p a H N

theorem enough (h : Q₁) (hu : Q₃ o c)
    (hl : ¬shortage p a H (U o c) x)
    (hh : ¬overflow p a N (Q₂ o c) x) :
    H ≤ ((U o c ∩ S₁).card:ℝ) := by
  have hs : H ≤ count (U o c) x := le_of_not_gt fun he => hl ⟨hu.2.1,he⟩
  have hv : count (Q₂ o c) x ≤ N := le_of_not_gt fun he => hh ⟨hu.2.2,he⟩
  rw [count_eq] at hs
  exact hs.trans (Nat.cast_le.mpr (card_le_card (subset_inter (filter_subset ..) (admitted h hu.1 hv))))

end AH.Thinning
