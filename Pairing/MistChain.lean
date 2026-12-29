module

public import Pairing.MistSpots
public import Pairing.ParkWalk
import Mathlib.Tactic.Linarith

/-! # Visiting all separated centers in the order of a tour of the connected set -/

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

def chain (E : Ω → Request n → Prop) (o : Ω) (i : ℕ) :
    ℕ → (Request n → Prop) → Site n → ℕ → Prop
  | 0,_,_,_ => True
  | k+1,S,x,m => ∃ y, S (i,y) ∧ E o (i,y) ∧ dist x y ≤ m ∧
    chain E o i k (fun b => S b ∧ distant (i,y) b) y (m-dist x y)

theorem chain.move (h : chain E o i k S y r) (hm : dist x y+r ≤ m) :
    chain E o i k S x m := by
  induction k generalizing S x y r m with
  | zero => trivial
  | succ k ih =>
    obtain ⟨z,hz,he,hd,hh⟩ := h
    have ht := dist_tri x y z
    exact ⟨z,hz,he,by omega,ih hh (by rw [dist_self]; omega)⟩

theorem chain.one (h : S (i,x)) (he : E o (i,x)) : chain E o i 1 S x r :=
  ⟨x,h,he,by simp,trivial⟩

theorem tour (hp : P ∈ Park.trail x r) (ha : A ⊆ P) (hd : scatter i A)
    (hs : ∀ z ∈ A, S (i,z)) (he : ∀ z ∈ A, E o (i,z)) :
    chain E o i A.card S x r := by
  induction r generalizing x A P S with
  | zero =>
    rw [Park.trail,mem_singleton] at hp
    subst P
    by_cases hx : x ∈ A
    · have heq := Subset.antisymm ha (singleton_subset_iff.mpr hx)
      rw [heq,card_singleton]
      exact chain.one (hs _ hx) (he _ hx)
    have hn : A = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      hx ((mem_singleton.mp (ha hz)) ▸ hz)
    rw [hn,card_empty]; trivial
  | succ r ih =>
    rw [Park.trail] at hp
    obtain ⟨y,hy,hq⟩ := mem_biUnion.mp hp
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
    have hu := mem_disk.mp hy
    by_cases hx : x ∈ A
    · have ht : A.erase x ⊆ B := fun z hz =>
        (mem_insert.mp (ha (mem_of_mem_erase hz))).resolve_left (mem_erase.mp hz).1
      have hv := ih (S := fun b => S b ∧ distant (i,x) b) hb ht (hd.down (erase_subset ..))
        (fun z hz => ⟨hs z (mem_of_mem_erase hz),hd x hx z (mem_of_mem_erase hz)
          (mem_erase.mp hz).1.symm⟩) (fun z hz => he z (mem_of_mem_erase hz))
      rw [← card_erase_add_one hx]
      exact ⟨x,hs _ hx,he _ hx,by simp,hv.move (by rw [dist_self]; omega)⟩
    have ht : A ⊆ B := fun z hz =>
      (mem_insert.mp (ha hz)).resolve_left (fun hh => hx (hh ▸ hz))
    exact (ih hb ht hd hs he).move (by omega)

end AH.Risk
