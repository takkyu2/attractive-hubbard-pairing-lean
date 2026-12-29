module

public import Pairing.LowOffers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Static certificates guarantee actual opportunities in every orientation -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray


variable {I Y E C : Type} [Fintype I] [Fintype Y] [Fintype E] [Fintype C]
  {u v : E → C} {p : Bool → C} {d : Y → C} {r : I ≃ Y}

variable {a : I → Tag Y E C} {b : I → Bool} {w : I → Option Bool}
  {s : Option Bool} {i : I} {z : Bool}

variable {P : I → Tag Y E C → ℝ}

variable {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {α η : ℝ} {D : ℕ} {c : C} {y : Y} {e : E}

variable {J : Type} {S : Finset J} {B T : ℝ}

def stock (a : I → Tag Y E C) (c : C) := ∑ i, bit (a i = cert c)
def short (a : I → Tag Y E C) (B : ℝ) := univ.filter fun c => stock a c < B
def available (u v : E → C) (a : I → Tag Y E C) (B : ℝ) := univ.filter fun e =>
  B ≤ stock a (u e) ∧ B ≤ stock a (v e)

namespace Contract

variable (h : Contract u v p d K P G η)
include h

theorem active_at (hn : mass u v p d P w r a b ≠ 0) (i : I) :
    gives u v p G i (a i) ∧ allowed (a i) (w i) ∧ accepts d (r i) (receipt u v p a w b i) := by
  have he : stake u v p d P i (r i) (w i) (a i) (b i) ≠ 0 :=
    fun h => hn (prod_eq_zero (mem_univ i) h)
  rw [stake,mul_ne_zero_iff] at he
  exact ⟨h.active i _ he.1,of_not_not (fun hh => he.2 (bit_false hh))⟩

theorem reserve (hn : mass u v p d P w r a b ≠ 0) (c : C) :
    stock a c ≤ supply G d w r c := by
  refine sum_le_sum fun i _ => bit_mono fun hi => ?_
  obtain ⟨hg,ha,he⟩ := h.active_at hn i
  rw [hi] at hg ha
  rw [receipt,hi] at he
  have hc : c = d (r i) := he
  refine ⟨?_,hc ▸ (show G i c from hg),hc⟩
  cases hx : w i with
  | none => rfl
  | some j => exact False.elim (by have := ha j hx; simp [cert,pin] at this)

theorem shortage (w : I → Option Bool) (r : I ≃ Y) (S : Finset C)
    (hs : ∀ c ∈ S, B ≤ supply G d w r c) :
    trials u v p d P w r (fun a _ => bit (S ⊆ short a T)) ≤
      Low.price η B T ^ S.card * raw K w r := by
  refine h.missing w r S (X := fun c => (cert c,false)) (Z := id)
    (fun _ _ he => by simpa [cert] using he) (fun c => ⟨.inl c,false,rfl,rfl⟩)
    (fun a _ => S ⊆ short a T) ?_
  intro a b _ ha c hc
  have he : stock a c < T := (mem_filter.mp (ha hc)).2
  refine ⟨hs c hc,le_trans ?_ he.le⟩
  exact sum_le_sum fun i _ => bit_mono fun h => (Prod.mk.inj h).1

end Contract
end AH.Label
