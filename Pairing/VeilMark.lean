module

public import Pairing.VeilPick
public import Pairing.ListFixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The selected disjoint subcollection satisfies bounds for all simultaneous subsets -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

open Cubic
variable [Fintype C]

def allSpots (C : Type) [Fintype C] (k : ℕ) : Finset (Spot C) := range k ×ˢ univ

def lit (E : Ω → Spot C → Prop) (k : ℕ) (o : Ω) :=
  (allSpots C k).filter (E o)

def marks (P : Ω → Finset (Spot C)) (k : ℕ) (o : Ω) :=
  univ.filter fun s : ↥(allSpots C k) => s.val ∈ P o

theorem mem_marks {P : Ω → Finset (Spot C)} {o : Ω} {i : ↥(allSpots C k)} :
    i ∈ marks P k o ↔ i.val ∈ P o := by simp [marks]

theorem payouts (P : Ω → Finset (Spot C)) (h : Joint μ d E (p^2))
    (hp : ∀ o, P o ⊆ lit E k o) (hd : ∀ o, pack d (P o)) :
    Grants μ (marks P k) 1 (fun i => (p ^ rad i.val)^2) := by
  intro S
  rw [one_mul]
  let R := S.image Subtype.val
  have eq : fee (p^2) R = ∏ i ∈ S, (p ^ rad i.val)^2 := by
    rw [fee,prod_image Subtype.val_injective.injOn]
    exact prod_congr rfl fun _ _ => by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [← eq]
  have hs (o) (h : S ⊆ marks P k o) : R ⊆ P o := by
    intro s hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp (h hi)).2
  by_cases he : ∃ o, S ⊆ marks P k o
  · obtain ⟨o,ho⟩ := he
    refine le_trans (μ.mono ?_) (h R ((hd o).down (hs _ ho)))
    exact fun w => bit_mono fun hh _ hr => (mem_filter.mp (hp w (hs _ hh hr))).2
  push Not at he
  simp only [fun o => bit_false (he o),μ.const]
  exact fee_pos (sq_nonneg _) _

end AH.Veil
