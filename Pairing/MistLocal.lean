module

public import Pairing.MistCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Disjoint witness balls and local inequalities tested against an exterior multiplier -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

def distant (a b : Request n) := 2^a.1 + 2^b.1 < dist a.2 b.2

theorem distant.symm (hd : distant a b) : distant b a := by
  rwa [distant,add_comm,dist_symm]

def fits (x : Site n) (r : ℕ) (a : Request n) := dist x a.2 + 2^a.1 ≤ r

theorem fits.disjoint (ha : fits x r a) (hb : fits y s b) (hd : r+s < dist x y) :
    distant a b := by
  have h₁ := dist_tri x a.2 y
  have h₂ := dist_tri a.2 b.2 y
  rw [dist_symm b.2 y] at h₂
  unfold fits at ha hb
  unfold distant
  omega

theorem fits.trans (ha : fits x r a) (h : dist y x+r ≤ s) : fits y s a := by
  have := dist_tri y x a.2
  unfold fits at *
  omega

def event (E : Ω → Request n → Prop) (Q : List (Request n)) (o : Ω) :=
  (Q.map fun a => bit (E o a)).prod

@[simp] theorem event_nil (E : Ω → Request n → Prop) (o : Ω) : event E [] o = 1 := rfl
@[simp] theorem event_cons (E : Ω → Request n → Prop) (a : Request n) (Q : List (Request n)) (o : Ω) :
    event E (a::Q) o = bit (E o a)*event E Q o := rfl

theorem event_nn (E : Ω → Request n → Prop) (Q : List (Request n)) (o : Ω) : 0 ≤ event E Q o := by
  induction Q with
  | nil => exact zero_le_one
  | cons a Q ih => exact mul_nonneg (bit_nn _) ih

theorem price_nn {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) (Q : List (Request n)) :
    0 ≤ priceOf g Q := by
  induction Q with
  | nil => exact zero_le_one
  | cons a Q ih => exact mul_nonneg (hg _).le ih

def Joint (μ : Mean Ω) (E : Ω → Request n → Prop) (β : ℕ) :=
  ∀ Q, Q.Pairwise distant → μ (event E Q) ≤ priceOf (tax β) Q

structure Bound (μ : Mean Ω) (E : Ω → Request n → Prop) (β : ℕ) (S : Request n → Prop)
    (V : Ω → ℝ) (c : ℝ) : Prop where
  nn : ∀ o, 0 ≤ V o
  pos : 0 ≤ c
  cap : ∀ Q, Q.Pairwise distant → (∀ a ∈ Q, S a) →
    μ (fun o => event E Q o * V o) ≤ priceOf (tax β) Q*c

def Local (μ : Mean Ω) (E : Ω → Request n → Prop) (β : ℕ)
    (x : Site n) (r : ℕ) (H : Ω → Prop) (d : ℝ) :=
  ∀ V c, Bound μ E β (fits x r) V c → μ (fun o => bit (H o)*V o) ≤ d*c

end AH.Risk
