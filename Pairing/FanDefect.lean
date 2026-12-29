module

public import Pairing.FanPlay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Suppression of all interactions with a fixed finite set of admissible partners -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {I B : Type} [Fintype I] {p : I → ℝ} {r : Dir I → ℝ} {q σ R K : ℝ}
  {S T U : Finset B} {𝒮 : Finset (Finset B)} {w w' : Word B I}
  {d : B → ℕ} {m n : ℕ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b
local notation "d₀" => (Fintype.card I : ℝ)
open Stopping

variable {X : Type} [AddCommGroup X] {δ : I → X} {L : ℕ} [NeZero L]
    (g : Spectral.Grid δ L) {z x y : X} {a c M : ℝ} {h : ℕ → ℝ}

variable {J : Type} [Fintype J] (z₀ : J → X) (v : J → Word B I)

variable {D E F G : ℝ}

variable {A : Gauge} {H : ℝ}

variable {ξ : I → ℤ}
local notation "p₂" => (fun _ : Dir I => (1:ℝ))

variable {b c' : X} {Z : ℝ}
local notation "f₁" => (fun j => z₀ j - x)
local notation "z₁" => (expand f₁ δ)
local notation "v₁" => (shadowWord v)
local notation "r₁" => (4*d₀*R+1)

def busy (v : J → Word B I) := univ.biUnion fun j => univ.filter fun b => v j b ≠ none

omit [Fintype I] in
theorem busy_iff {e : B} : e ∈ busy v ↔ ∃ j, v j e ≠ none := by
  simp [busy]


/-- The bins meeting the cuts must stay free of motion even at neighbours of the cut. -/
def edgeTimes (d : B → ℕ) :=
  (univ.filter fun i => ∀ j, d i ≤ d j) ∪ (univ.filter fun i => ∀ j, d j ≤ d i)

theorem edge_iff {i : B} :
    i ∈ edgeTimes d ↔ (∀ j, d i ≤ d j) ∨ (∀ j, d j ≤ d i) := by simp [edgeTimes]

theorem edge_card (hd : Function.Injective d) : (edgeTimes d).card ≤ 2 := by
  apply le_trans (card_union_le _ _)
  refine Nat.add_le_add (show _ ≤ 1 from card_le_one.mpr ?_) (show _ ≤ 1 from card_le_one.mpr ?_)
  · intro i hi j hj
    exact hd (le_antisymm ((mem_filter.mp hi).2 j) ((mem_filter.mp hj).2 i))
  intro i hi j hj
  exact hd (le_antisymm ((mem_filter.mp hj).2 i) ((mem_filter.mp hi).2 j))

def paused (v : J → Word B I) (d : B → ℕ) := busy v ∪ edgeTimes d

omit [Fintype I] in
theorem paused_iff {e : B} : e ∈ paused v d ↔ (∃ j, v j e ≠ none) ∨ e ∈ edgeTimes d := by
  rw [paused,mem_union,busy_iff]

omit [Fintype I] in
theorem busy_time (hd : Function.Injective d) (hu : ∀ b, 0 ≤ u b) (ht : Θ < A.n)
    (hv : ∀ j, preparedBoth A d u a R (v j)) {η : ℝ}
    (hη : 0 ≤ η) (hc : ∀ b, u b ≤ η) :
    elapsed u (paused v d) ≤ (Fintype.card J * (A.n*A.hops) + 2) * η := by
  have hh : ((paused v d).card:ℝ) ≤ Fintype.card J * (A.n*A.hops) + 2 := by
    refine le_trans ((Nat.cast_le (α := ℝ)).mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    refine add_le_add ?_ (by exact_mod_cast edge_card hd)
    apply le_trans ((Nat.cast_le (α := ℝ)).mpr (card_biUnion_le ..))
    rw [Nat.cast_sum]
    exact (sum_le_sum fun j _ => paced_total hu ht (hv j).1.1.1).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  exact (sum_le_sum fun b (_ : b ∈ paused v d) => hc b).trans
    ((by rw [sum_const,nsmul_eq_mul] : (∑ _ ∈ paused v d, η) = (paused v d).card*η).le.trans
      (mul_le_mul_of_nonneg_right hh hη))

def penaltyPair (I : Type) [Fintype I] (A : Gauge) (a R q σ T η : ℝ) (k : ℕ) :=
  exclusion I A a R q σ
    (((k:ℝ)*Fintype.card (Option (Dir I)))*ceilingFee I A a T) +
    2*(Fintype.card I:ℝ)*((k * (A.n*A.hops) + 2)*η)

variable [Nonempty I] {η : ℝ}
theorem collision_upper (s : Stem u (0 : I → ℝ) L a R q σ)
    (t : permitted u (0 : I → ℝ) L A) (hd : Function.Injective d)
    (f : Feasible u (0 : I → ℝ) A)
    (hη : 0 ≤ η) (hc : ∀ b, u b ≤ η)
    (hi : ∀ j, r₁ < (mileage g (z₀ j-x):ℝ))
    (hj : ∀ j, r₁ < (mileage g (z₀ j+dest δ (v j)-y):ℝ))
    (hv : ∀ j, preparedBoth A d u a R (v j)) :
    restricted p₂ u (fun w => ¬safe z₀ v δ d (paused v d) x w ∧ dest δ w = y-x) ≤
      penaltyPair I A a R q σ Θ η (Fintype.card J) := by
  have h := few_free g z₁ v₁ s t hd (audience_out g z₀ v hv hi)
    (audience_in g z₀ v hv hj) f rfl (paused v d)
  rw [Fintype.card_prod,Nat.cast_mul] at h
  refine le_trans (restricted_le (fun _ => zero_le_one) s.nonneg ?_)
    (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (busy_time v hd s.nonneg f.long hv hη hc) (by positivity))))
  exact fun w hw => ⟨fun he => hw.1 ⟨evades_off z₀ v he.1,he.2⟩,hw.2⟩

end AH.Census.Group.Heat.Motion
