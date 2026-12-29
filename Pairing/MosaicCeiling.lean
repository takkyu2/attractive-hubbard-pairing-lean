module

public import Pairing.MosaicRecord
public import Pairing.ThinRetain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A volume independent bound on all occupied initial sites near a destination -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

open Records Census.Face Census.Group GibbsTrace Thinning
variable [Fintype C] {K ν p t U μ β : ℝ} [NeZero (cell K ν)]
    {i : I} {j : ℕ} {b : Bin m} {a₀ : Fin (AH.side m)} {T : Record X (AH.side m)}
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "d₄" => Fintype.card I
local notation "P₄" => pool I K ν
local notation "𝜋₄" => A.locate g o (4*w₄)
local notation "𝑣₄" => A.vertex g o (4*w₄)
local notation "𝑀₄" => Mesh L n (4*w₄)

open Sweep Wick.Clock
local notation "𝑆₄" => stock g T a₀ w₄
local notation "𝑊₄" => (occupancyCap I K ν)
variable {π : X → C}

def allowance (B r : ℕ) : ℝ := ((B*(2*r+1)^4:ℕ):ℝ) * 8 * (2*10^32)

omit [Fintype C] [NeZero L] [Fintype X] [AddCommGroup X] in
theorem cover_count {J : Type} {S : Finset J} {V : Finset X} (F : J → Finset X)
    (hs : ∀ x ∈ V, ∃ a ∈ S, x ∈ F a) (hu : ∀ a ∈ S, ((F a).card:ℝ) ≤ p) :
    (V.card:ℝ) ≤ (S.card:ℝ)*p := by
  have he : V ⊆ S.biUnion F := fun x hx => mem_biUnion.mpr (hs x hx)
  refine (Nat.cast_le.mpr ((card_le_card he).trans (card_biUnion_le ..))).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum hu).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem ceiling (h : 𝑀₄) (hd : Measure d') (hi : ∀ a b, d' a b ≤ d a b)
    (hg : Growth d' B) (hdim : d₄ ≤ 3) (hM : 0 ≤ P₄)
    (hu : normal g 𝜋₄ d' (r+1) K ν a₀ true T c) :
    ((neighbors d' r 𝜋₄ (occupied I a₀) T c).card:ℝ) ≤ allowance B r * P₄ := by
  let S := diskAt d' c r ×ˢ (univ : Finset (I → Bool))
  let F (j : C × (I → Bool)) := 𝑆₄ (splitPoint g (4*w₄) (𝑣₄ j.1) j.2)
  refine le_trans (cover_count (S := S) (p := 𝑊₄) F ?_ ?_) ?_
  · intro x hx
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    obtain ⟨b,hb⟩ := splitBox g (A.outer g o h x)
    exact ⟨(𝜋₄ x,b),mem_product.mpr ⟨mem_diskAt.mpr hx'',mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _,hb,(mem_filter.mp hx').2⟩⟩
  · rintro ⟨a,b⟩ hab
    apply hu.high
    have ht := (hd.tri _ _ _).trans (Nat.add_le_add (A.cornerNear g o h hi a b)
      (mem_diskAt.mp (mem_product.mp hab).1))
    rwa [Nat.add_comm] at ht
  rw [cap_eq,allowance,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by norm_num)) hM
  rw [show S.card = (diskAt d' c r).card * 2^d₄ by
    simp [S,card_product],Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr (hg _ _))
    ((Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hdim)).trans_eq
      (by norm_num)) (by positivity) (by positivity)

end Atlas

end AH.Mosaic
