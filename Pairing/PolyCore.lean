module

public import Pairing.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # A finite polymer transform with noncommuting deletion operators -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Cluster
open Function

variable {X I : Type} {U V W S : Finset I} {i j : I} {T R : Finset X}
  {f g k : Finset X → ℝ} {w : I → ℝ} {M : ℝ}

structure System (I X : Type) where
  ready : I → Finset X
  used : I → Finset X
  amount : I → ℝ
  apart : I → I → Prop
  nn : ∀ i, 0 ≤ amount i
  consumes : ∀ i, (used i).Nonempty
  inside : ∀ i, used i ⊆ ready i
  sym : ∀ i j, apart i j → apart j i
  separate : ∀ i j, apart i j → Disjoint (ready i) (used j)

namespace System
variable (P : System I X)
def mix (S : Finset I) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → P.apart i j
def present (S : Finset I) (T : Finset X) := ∀ i ∈ S, P.ready i ⊆ T
def layer (U : Finset I) (f : Finset X → ℝ) (T : Finset X) :=
  if P.mix U ∧ P.present U T then (∏ i ∈ U, P.amount i)*f (T \ U.biUnion P.used) else 0

def step (i : I) (f : Finset X → ℝ) (T : Finset X) :=
  if P.ready i ⊆ T then P.amount i * f (T \ P.used i) else 0
def near (U : Finset I) (i : I) := U.filter (P.apart i)

def apply (U : Finset I) : (Finset X → ℝ) →ₗ[ℝ] (Finset X → ℝ) where
  toFun f T := ∑ S ∈ U.powerset, P.layer S f T
  map_add' f g := by
    ext T
    simp only [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun S _ => by unfold layer; split <;> simp [mul_add]
  map_smul' c f := by
    ext T
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun S _ => by unfold layer; split <;> simp [mul_left_comm]

theorem at_set (U : Finset I) (f : Finset X → ℝ) (T : Finset X) :
    P.apply U f T = ∑ S ∈ U.powerset, P.layer S f T := rfl

theorem mix_more (hi : i ∉ S) :
    P.mix (insert i S) ↔ P.mix S ∧ ∀ j ∈ S, P.apart i j := by
  constructor
  · exact fun h => ⟨fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk),
      fun j hj => h i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (fun he => hi (he.symm ▸ hj))⟩
  rintro ⟨hs,ha⟩ j hj k hk h
  rcases mem_insert.mp hj with rfl|h₁ <;> rcases mem_insert.mp hk with rfl|h₂
  · exact False.elim (h rfl)
  · exact ha _ h₂
  · exact P.sym _ _ (ha _ h₁)
  exact hs _ h₁ _ h₂ h

end System
end AH.Cluster
