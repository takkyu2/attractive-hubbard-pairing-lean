module

public import Pairing.MistPool
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Point witnesses and the cost of missing a specified site -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}
  {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

def dots (X : Ω → Finset (Site n)) (o : Ω) (a : Request n) :=
  a.1 = 0 ∧ a.2 ∈ X o

theorem dots_le {A : Finset (Site n)}
    (hb : 0 ≤ c) (hc : c ≤ tax β 0) (h : ∀ F, μ (fun o => bit (F ⊆ X o)) ≤ c^F.card)
    (hQ : Q.Pairwise distant) (hA : ∀ a ∈ Q, a.2 ∉ A) :
    μ (fun o => event (dots X) Q o * bit (A ⊆ X o)) ≤ priceOf (tax β) Q * c^A.card := by
  induction Q generalizing A with
  | nil => simpa using h A
  | cons a Q ih =>
    obtain ⟨ha,hQ⟩ := List.pairwise_cons.mp hQ
    obtain ⟨hd,hA⟩ := List.forall_mem_cons.mp hA
    by_cases hz : a.1 = 0
    · have he : ∀ b ∈ Q, b.2 ∉ insert a.2 A := by
        intro b h'
        rw [mem_insert,not_or]
        refine ⟨fun he => ?_,hA b h'⟩
        have := ha b h'
        simp [distant,he] at this
      have hi := ih hQ he
      rw [card_insert_of_notMem hd,pow_succ] at hi
      refine le_trans (b := μ (fun o => event (dots X) Q o * bit (insert a.2 A ⊆ X o)))
        (μ.mono fun o => ?_) (hi.trans ?_)
      · rw [event_cons,mul_assoc,insert_subset_iff,bit_and]
        simp only [dots,hz,true_and]
        exact (mul_left_comm ..).le
      rw [price_cons,hz]
      have := mul_le_mul_of_nonneg_right hc (mul_nonneg
        (price_nn (tax_pos β) Q) (pow_nonneg hb A.card))
      linarith
    simp only [event_cons,show ∀ o, bit (dots X o a) = 0 from
      fun o => bit_false (fun hh => hz hh.1),zero_mul,Mean.const]
    exact mul_nonneg (price_nn (tax_pos _) _) (pow_nonneg hb _)

theorem thin_of_subsets (hb : 0 ≤ c) (hc : c ≤ tax β 0)
    (h : ∀ F, μ (fun o => bit (F ⊆ X o)) ≤ c^F.card) : Thin μ β X := by
  refine ⟨dots X,1,⟨fun _ _ ha => ha.1.trans_lt (by decide),
    fun _ _ hx => ⟨0,rfl,hx⟩⟩,fun Q hQ => ?_⟩
  simpa [bit] using dots_le (A := ∅) hb hc h hQ (by simp)

theorem Thin.point (h : Thin μ β X) (hβ : 1 ≤ β) (x : Site n) :
    μ (fun o => bit (x ∈ X o)) ≤ 2*tax β 0 := by
  obtain ⟨E,k,hc,he⟩ := h
  have hh := he.bound (fun _ => True)
  have hi (i : ℕ) (_ : i ∈ Ico 0 k) :
      μ (fun o => bit (E o (i,x)) * 1) ≤ tax β i := by
    simpa using hh.single (a := (i,x)) trivial
  have hl := any_le (μ := μ) (J := Ico 0 k) (P := fun i o => E o (i,x))
    (V := fun _ => 1) (g := tax β) (fun _ => zero_le_one) hi
  refine le_trans (μ.mono fun o => ?_) (hl.trans (tax_tail hβ _ _))
  rw [mul_one]
  refine bit_mono fun hx => ?_
  obtain ⟨i,hh⟩ := hc.covers o x hx
  exact ⟨i,mem_Ico.mpr ⟨Nat.zero_le _,hc.bound o _ hh⟩,hh⟩

end AH.Risk
