module

public import Pairing.MistPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Selecting separated witnesses within one density cluster -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

variable {P D A B U : Finset (Site n)}

def scatter (i : ℕ) (A : Finset (Site n)) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → distant (i,x) (i,y)

theorem scatter.down (h : scatter i A) (hs : B ⊆ A) : scatter i B :=
  fun x hx y hy => h x (hs hx) y (hs hy)

theorem scatter.add (h : scatter i A) (hx : ∀ y ∈ A, 2^i+2^i < dist x y) :
    scatter i (insert x A) := by
  intro a ha b hb he
  rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
  · contradiction
  · exact hx b hb'
  · exact distant.symm (hx a ha')
  exact h a ha' b hb' he

theorem packing (i : ℕ) (B : Finset (Site n)) :
    ∃ A ⊆ B, scatter i A ∧ B.card ≤ 25*(2^i)^2*A.card := by
  let F := B.powerset.filter (scatter i)
  have hf : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [scatter]⟩⟩
  obtain ⟨A,hA,hm⟩ := exists_max_image F Finset.card hf
  obtain ⟨hs,ha⟩ := mem_filter.mp hA
  have hu := mem_powerset.mp hs
  refine ⟨A,hu,ha,?_⟩
  have h₁ : B ⊆ A.biUnion (fun y => disk y (2^i+2^i)) := by
    intro x hx
    by_contra hn
    have ht : ∀ y ∈ A, 2^i+2^i < dist x y := by
      intro y hy
      rw [dist_symm]
      exact lt_of_not_ge fun h => hn (mem_biUnion.mpr ⟨y,hy,mem_disk.mpr h⟩)
    have h₀ : x ∉ A := fun he => by simpa using ht x he
    have hh := hm (insert x A) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hx hu),ha.add ht⟩)
    rw [card_insert_of_notMem h₀] at hh
    omega
  have h₂ (y : Site n) : (disk y (2^i+2^i)).card ≤ 25*(2^i)^2 := by
    apply (disk_card ..).trans
    have hh : 0 < (2:ℕ)^i := by positivity
    nlinarith
  refine ((card_le_card h₁).trans card_biUnion_le).trans ((sum_le_sum (fun a _ => h₂ a)).trans_eq ?_)
  rw [sum_const,smul_eq_mul,mul_comm]

def width (i : ℕ) : ℕ := 2^(12+3*i)

theorem pack_width (i k : ℕ) : 82*2^i*(25*(2^i)^2*k) ≤ width i*k := by
  rw [width,pow_add,mul_comm 3 i,pow_mul]
  nlinarith [Nat.zero_le ((2^i:ℕ)^3*k)]

end AH.Risk
