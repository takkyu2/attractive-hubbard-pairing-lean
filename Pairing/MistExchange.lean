module

public import Pairing.MistBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transferring a disjoint-ball law by local estimates against exterior tests -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

theorem fits.away (ha : fits x r a) (hd : r+s < dist x y) :
    2^a.1+s < dist a.2 y := by
  have := dist_tri x a.2 y
  unfold fits at ha
  omega

theorem fits.away' (ha : fits x r a) (hd : s+r < dist y x) :
    s+2^a.1 < dist y a.2 := by
  rw [add_comm,dist_symm] at hd ⊢
  exact ha.away hd

theorem event_append (E : Ω → Request n → Prop) (Q C : List (Request n)) (o : Ω) :
    event E (Q++C) o = event E Q o * event E C o := by
  simp [event,List.prod_append]

theorem price_append (g : ℕ → ℝ) (Q C : List (Request n)) :
    priceOf g (Q++C) = priceOf g Q * priceOf g C := by
  simp [priceOf,List.prod_append]

def spaced (ρ : ℕ → ℕ) (a b : Request n) := ρ a.1 + ρ b.1 < dist a.2 b.2

variable {ρ : ℕ → ℕ} {g : ℕ → ℝ}

theorem exchange (hj : Joint μ E β) (hg : ∀ i, 0 < g i)
    (hl : ∀ a : Request n, Local μ E β a.2 (ρ a.1) (fun o => E' o a) (g a.1))
    (hq : Q.Pairwise (spaced ρ)) (hc : C.Pairwise distant)
    (hs : ∀ a ∈ Q, ∀ b ∈ C, ρ a.1 + 2^b.1 < dist a.2 b.2) :
    μ (fun o => event E' Q o * event E C o) ≤ priceOf g Q * priceOf (tax β) C := by
  induction Q generalizing C with
  | nil => simpa using hj C hc
  | cons a Q ih =>
    obtain ⟨hp,hq'⟩ := List.pairwise_cons.mp hq
    have ha := hs a (List.mem_cons_self ..)
    have hb : Bound μ E β (fits a.2 (ρ a.1))
        (fun o => event E' Q o * event E C o) (priceOf g Q * priceOf (tax β) C) := by
      refine ⟨fun o => mul_nonneg (event_nn ..) (event_nn ..),
        mul_nonneg (price_nn hg _) (price_nn (tax_pos _) _),?_⟩
      intro L ht he
      have h₁ : (L++C).Pairwise distant := List.pairwise_append.mpr
        ⟨ht,hc,fun b hb c hh => (he b hb).away (ha c hh)⟩
      have h₂ : ∀ b ∈ Q, ∀ c ∈ L++C, ρ b.1 + 2^c.1 < dist b.2 c.2 := by
        intro b hb c hh
        rcases List.mem_append.mp hh with h|h
        · refine (he c h).away' ?_
          rw [dist_symm,add_comm]
          exact hp b hb
        exact hs b (List.mem_cons_of_mem _ hb) c h
      simpa only [event_append,price_append,mul_assoc,mul_comm,mul_left_comm] using ih hq' h₁ h₂
    simp only [event_cons,price_cons,mul_assoc]
    simpa only [mul_assoc] using hl a _ _ hb

theorem transfer (hj : Joint μ E β) (hg : ∀ i, 0 < g i)
    (hl : ∀ a : Request n, Local μ E β a.2 (ρ a.1) (fun o => E' o a) (g a.1))
    (hq : Q.Pairwise (spaced ρ)) :
    μ (event E' Q) ≤ priceOf g Q := by
  simpa using exchange hj hg hl hq (C := []) (by simp) (by simp)

end AH.Risk
