module

public import Pairing.MistUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a bond joint tail to all dual endpoints -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

open Park (incident ends)
variable {U : Ω → Finset (Bond n)} {F : Finset (Bond n)} {q : ℝ}

def Sparse (μ : Mean Ω) (q : ℝ) (U : Ω → Finset (Bond n)) :=
  ∀ F, μ (fun o => bit (F ⊆ U o)) ≤ q^F.card

def hit (U : Ω → Finset (Bond n)) (o : Ω) (a : Request n) :=
  a.1 = 0 ∧ a.2 ∈ ends (U o)

theorem hit_le (hh : hit U o a) : ∃ e ∈ incident {a.2}, e ∈ U o := by
  obtain ⟨e,he,hx⟩ := Park.ends_mem.mp hh.2
  exact ⟨e,Park.incident_iff.mpr (hx.imp (fun h => mem_singleton.mpr h.symm)
    (fun h => mem_singleton.mpr h.symm)),he⟩

theorem distant.disj (h : distant a b) : Disjoint (incident {a.2}) (incident {b.2}) := by
  apply Park.aside.edges
  intro x hx y hy
  rw [mem_singleton.mp hx,mem_singleton.mp hy]
  have ha : (0:ℕ) < 2^a.1 := by positivity
  have hb : (0:ℕ) < 2^b.1 := by positivity
  unfold distant at h
  omega

theorem Sparse.hit_le (h : Sparse μ q U) (hq : 0 ≤ q) (hb : 4*q ≤ tax β 0)
    (hQ : Q.Pairwise distant) (hF : ∀ a ∈ Q, Disjoint F (incident {a.2})) :
    μ (fun o => event (hit U) Q o * bit (F ⊆ U o)) ≤ priceOf (tax β) Q * q^F.card := by
  induction Q generalizing F with
  | nil => simpa using h F
  | cons a Q ih =>
    obtain ⟨ha,hQ⟩ := List.pairwise_cons.mp hQ
    obtain ⟨hd,hF⟩ := List.forall_mem_cons.mp hF
    by_cases hz : a.1 = 0
    · let V := fun o => event (hit U) Q o * bit (F ⊆ U o)
      have hv (o) : 0 ≤ V o := mul_nonneg (event_nn ..) (bit_nn _)
      have he (e) (he : e ∈ incident {a.2}) :
          μ (fun o => bit (e ∈ U o)*V o) ≤ priceOf (tax β) Q*q^(F.card+1) := by
        have hn : e ∉ F := disjoint_right.mp hd he
        have hi := ih (F := insert e F) hQ (fun b h' =>
          disjoint_insert_left.mpr ⟨disjoint_left.mp (ha b h').disj he,hF _ h'⟩)
        rw [card_insert_of_notMem hn] at hi
        refine le_trans (μ.mono fun o => ?_) hi
        rw [insert_subset_iff,bit_and]
        dsimp [V]
        exact le_of_eq (mul_left_comm ..)
      have hx := any_le (J := incident {a.2}) (P := fun e o => e ∈ U o)
        (g := fun _ => priceOf (tax β) Q*q^(F.card+1)) hv he
      refine (μ.mono (fun o => ?_)).trans (hx.trans ?_)
      · rw [event_cons,mul_assoc]
        exact mul_le_mul_of_nonneg_right (bit_mono AH.Risk.hit_le) (hv _)
      rw [sum_const,nsmul_eq_mul,price_cons,hz,pow_succ]
      have hl : ((incident {a.2}).card:ℝ) ≤ 4 := by
        exact_mod_cast (Park.incident_size ({a.2} : Finset (Site n))).trans (by simp)
      have hr := (mul_le_mul_of_nonneg_right hl hq).trans hb
      have := mul_le_mul_of_nonneg_right hr (mul_nonneg
        (price_nn (tax_pos β) Q) (pow_nonneg hq F.card))
      linarith
    simp only [event_cons,show ∀ o, bit (hit U o a) = 0 from
      fun o => bit_false (fun hh => hz hh.1),zero_mul,Mean.const]
    exact mul_nonneg (price_nn (tax_pos _) _) (pow_nonneg hq _)

theorem Sparse.thin (h : Sparse μ q U) (hq : 0 ≤ q) (hb : 4*q ≤ tax β 0) :
    Thin μ β (fun o => ends (U o)) := by
  refine ⟨hit U,1,⟨fun _ _ ha => ha.1.trans_lt (by decide),
    fun _ _ hx => ⟨0,rfl,hx⟩⟩,fun Q hQ => ?_⟩
  simpa [bit] using h.hit_le (F := ∅) hq hb hQ (by simp)

end AH.Risk
