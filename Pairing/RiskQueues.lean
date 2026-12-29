module

public import Pairing.RiskPrice

/-! # Preserving separation when a request is replaced by a large-witness flag -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

structure Safe (Q C : List (Request n)) : Prop where
  pair : C.Pairwise apart
  sep : ∀ a ∈ Q, ∀ b ∈ C, apart a b

structure Plan (j : ℕ) (Q R C : List (Request n)) : Prop where
  q : Queues j Q R
  new : Safe Q C
  old : Safe R C

theorem Safe.tail (h : Safe (a::Q) C) : Safe Q C :=
  ⟨h.pair,fun _ hb _ hc => h.sep _ (List.mem_cons_of_mem _ hb) _ hc⟩

theorem Safe.alarm (h : Safe (a::Q) C) (hp : (a::Q).Pairwise apart) : Safe Q (a::C) := by
  refine ⟨List.pairwise_cons.mpr ⟨h.sep a (List.mem_cons_self ..),h.pair⟩,?_⟩
  intro b hb c hc
  rcases List.mem_cons.mp hc with rfl|ht
  · exact ((List.pairwise_cons.mp hp).1 _ hb).symm
  exact h.tail.sep _ hb _ ht

theorem Plan.child (h : Plan j (a::Q) R C) (hi : inside a b) :
    ∀ c ∈ C, apart b c := fun c hc => (h.new.sep a (List.mem_cons_self ..) c hc).move hi

theorem Plan.single (h : Plan j (a::Q) R C) (hi : inside a b) (hj : b.1 ≤ j) :
    Plan j Q (b::R) C := by
  refine ⟨h.q.single hi hj,h.new.tail,h.old.pair,?_⟩
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hh
  · exact h.child hi
  exact h.old.sep _ hh

theorem Plan.pair (h : Plan j ((j+1,x)::Q) R C) (hy : y ∈ ringSites j x) :
    Plan j Q ((lag j,x)::(lag j,y)::R) C := by
  refine ⟨h.q.pair hy,h.new.tail,h.old.pair,?_⟩
  intro d hd
  simp only [List.mem_cons] at hd
  rcases hd with rfl|rfl|hh
  · exact h.child (fork hy).1
  · exact h.child (fork hy).2.1
  exact h.old.sep _ hh

theorem Plan.alarm (h : Plan j (a::Q) R C) : Plan j Q R (a::C) := by
  have hh := h.new.alarm h.q.next.1
  refine ⟨?_,hh,hh.pair,?_⟩
  · have hk := h.q.replace (C := []) ⟨by simp,by simp⟩ (by simp)
    simpa using hk
  intro b hb c hc
  rcases List.mem_cons.mp hc with rfl|ht
  · exact (h.q.sep _ (List.mem_cons_self ..) _ hb).symm
  exact h.old.sep _ hb _ ht

end AH.Risk
