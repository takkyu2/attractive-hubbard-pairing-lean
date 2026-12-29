module

public import Pairing.PulseSet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One physical amplitude per listed ordinary move -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "ℛ" => finePins I T
local notation "ℛ₂" => finePins I T'
local notation "Λ" => lines δ t U μ β T

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}
local notation "Λ₂" => lines δ t U μ β T'

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}
local notation "𝓡" => ordinary A r
local notation "𝓡₂" => ordinary A' r'
local notation "q₁" => Beacon.quoteCost δ t U μ β T A r
local notation "q₂" => Beacon.quoteCost δ t U μ β T' A' r'

structure Product (M : SqR (Node X I (side n))) (V : Finset (Block X I n)) (q : ℝ) : Prop where
  pos : 0 < q
  total : ∑ z ∈ V, wages M z = Real.log q

omit [AddCommGroup X] in
theorem product [Fintype ρ] {f : ρ → Block X I n} {g : ρ → ℝ} (hf : Function.Injective f)
    (hg : ∀ i, ((f i).tile M).volume = g i) (hn : ∀ i, g i ≠ 0) :
    Product M (univ.image f) (∏ i, (g i)^2) := by
  refine ⟨prod_pos fun i _ => sq_pos_of_ne_zero (hn i),?_⟩
  rw [sum_image hf.injOn,Real.log_prod (fun i _ => pow_ne_zero _ (hn i))]
  simp only [wages,hg,Real.log_pow,Nat.cast_ofNat]

omit [AddCommGroup X] in
theorem Product.join {q' : ℝ} (ha : Product M V q) (hb : Product M V' q')
    (hd : Disjoint V V') : Product M (V ∪ V') (q*q') := by
  refine ⟨mul_pos ha.pos hb.pos,?_⟩
  rw [sum_union hd,ha.total,hb.total,Real.log_mul ha.pos.ne' hb.pos.ne']

def adds (A : σ → Block X I n) (r : κ → σ) (A' : τ → Block X I n)
    (r' : κ' → τ) (V : Finset (Block X I n)) :=
  ordinary A' r' = ordinary A r ∪ V ∧ Disjoint (ordinary A r) V

theorem movement (hg : sameClock T T') (h : adds A r A' r' V) (hp : Product Λ V q) :
    (∑ z ∈ 𝓡₂, wages Λ₂ z) - (∑ z ∈ 𝓡, wages Λ z) = Real.log q := by
  rw [← hg.same_lines,h.1,sum_union h.2,hp.total,add_sub_cancel_left]

theorem increment [Fintype κ] [Fintype κ'] [LinearOrder σ] [LinearOrder τ] (hg : sameClock T T')
    (ha : Tiled ℛ Λ A) (hb : Tiled ℛ₂ Λ₂ A') (h : adds A r A' r' V) (hp : Product Λ V q) :
    2*(q₂-q₁) = Real.log q + (2*mainCost δ t U μ β T' A' - 2*mainCost δ t U μ β T A) := by
  rw [mul_sub,quote hb,quote ha,add_sub_add_comm,movement hg h hp]

end Pulse
end AH.Census.Group
