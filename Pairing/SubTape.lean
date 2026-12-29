module

public import Pairing.PreparedLaw

/-! # Reading a bin depends only on the tape at that bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {J X I C : Type} [AddCommGroup X] {e : J ↪ X} {δ : I → X}
  {F : J → C} {c : C} {n : ℕ} {b : Bin n} {R R' : Tape n J}
  {L h K : ℕ} {x η t U β D₀ : ℝ}

def EqualOnBin (b : Bin n) (R R' : Tape n J) := ∀ v ∈ b.indices, R v = R' v

namespace EqualOnBin

variable (g : EqualOnBin b R R')
include g

theorem marks (j : J) (i : ℕ) (p : Bool) : b.marks R j i p ↔ b.marks R' j i p := by
  by_cases hi : i < b.len
  · rw [Bin.marks,Bin.marks,g _ (b.slot_mem hi)]
  simp only [Bin.marks,hi,false_and]

theorem frequent_iff : frequent F c b R L ↔ frequent F c b R' L := by
  simp only [frequent,g.marks]

theorem stays_iff : stays F c b R ↔ stays F c b R' := by
  simp only [stays,g.marks]

theorem read (h₁ : regularBin e δ F c b R h) : regularBin e δ F c b R' h := by
  rcases h₁ with hs|⟨k,a,u,v,hr,hp⟩
  · exact Or.inl (g.stays_iff.mp hs)
  refine Or.inr ⟨k,a,u,v,?_,hp.mem,(g _ (b.slot_mem hp.mem)).symm.trans hp.empty,
    hp.shift,hp.alters,?_⟩
  · simpa only [room,g.marks] using hr
  simpa only [g.marks] using hp.follow

theorem pairs (j k : J) : hits b R j k = hits b R' j k := by
  funext i
  unfold hits
  rw [g _ (show b.emb i ∈ b.indices from b.slot_mem i.isLt)]

end EqualOnBin

end AH.Census.Group
