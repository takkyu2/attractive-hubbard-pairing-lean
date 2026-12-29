module

public import Pairing.Strand

/-! # Combining directed strands with independently chosen endpoint times -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock.Bundle
open GibbsTrace ArrayCore Strands

variable {X C : Type} {n : ℕ} {σ κ : C → Type}
  {A : ∀ c, σ c → Placed n X} {E : ∀ c, Finset (σ c)}
  {l r : ∀ c, κ c → σ c} {V : C → Finset X}
  {R : Pins n X} {L : SqR (Grid n X)} {c b : C}

def row {D : Type} (f : ∀ c, σ c → D) (j : Σ c, σ c) := f j.1 j.2

def key (f : ∀ c, κ c → σ c) (j : Σ c, κ c) : Σ c, σ c := ⟨j.1,f j.1 j.2⟩

theorem key_mem (j : σ c) :
    (⟨c,j⟩ : Σ c, σ c) ∈ Set.range (key l) ↔ j ∈ Set.range (l c) := by
  constructor
  · rintro ⟨⟨b,i⟩,he⟩
    obtain rfl : b = c := congrArg Sigma.fst he
    exact ⟨i,eq_of_heq (Sigma.mk.inj he).2⟩
  rintro ⟨i,rfl⟩
  exact ⟨⟨c,i⟩,rfl⟩

theorem key_inj (h : ∀ c, Function.Injective (l c)) : Function.Injective (key l) := by
  rintro ⟨c,i⟩ ⟨b,j⟩ he
  obtain rfl : c = b := congrArg Sigma.fst he
  exact congrArg (Sigma.mk c) (h c (eq_of_heq (Sigma.mk.inj he).2))

variable [Fintype C]

def collect (E : ∀ c, Finset (σ c)) := univ.sigma E

theorem member {j : σ c} : (⟨c,j⟩ : Σ c, σ c) ∈ collect E ↔ j ∈ E c := by
  simp only [collect,mem_sigma,mem_univ,true_and]

theorem marked {z : Grid n X} :
    marks (row A) (collect E) (key r) z ↔ ∃ c, marks (A c) (E c) (r c) z := by
  constructor
  · rintro ⟨⟨c,j⟩,hj,hn,he⟩
    exact ⟨c,j,member.mp hj,fun hi => hn ((key_mem j).mpr hi),he⟩
  rintro ⟨c,j,hj,hn,he⟩
  exact ⟨⟨c,j⟩,member.mpr hj,fun hi => hn ((key_mem j).mp hi),he⟩

theorem strands (h : ∀ c, Strands (A c) (E c) (l c) (r c)) :
    Strands (row A) (collect E) (key l) (key r) := by
  refine ⟨?_,?_,?_,key_inj (fun c => (h c).start),key_inj (fun c => (h c).finish),?_,?_⟩
  · rintro ⟨c,j⟩ hj
    exact (h c).live j (member.mp hj)
  · rintro ⟨c,i⟩
    exact ⟨member.mpr ((h c).early i).1,((h c).early i).2⟩
  · rintro ⟨c,i⟩
    exact ⟨member.mpr ((h c).late i).1,((h c).late i).2⟩
  · rintro ⟨c,i⟩ ⟨b,j⟩ he
    obtain rfl : c = b := congrArg Sigma.fst he
    exact (h c).apart i j (eq_of_heq (Sigma.mk.inj he).2)
  intro z
  refine marked.trans ?_
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨j,hj,hn,he⟩ := ((h c).flow z).mp hc
    exact ⟨⟨c,j⟩,member.mpr hj,fun hi => hn ((key_mem j).mp hi),he⟩
  rintro ⟨⟨c,j⟩,hj,hn,he⟩
  exact ⟨c,((h c).flow z).mpr ⟨j,member.mp hj,fun hi => hn ((key_mem j).mpr hi),he⟩⟩

end AH.Wick.Clock.Bundle
