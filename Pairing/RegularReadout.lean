module

public import Pairing.BinFamily

/-! # Recovering a sequence of ordinary moves from the actual tape -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {J C X I B : Type} [Fintype B] [AddCommGroup X]
  (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (D : B → Bin n) (R : Tape n J)

structure ordinary (K L h : ℕ) : Prop where
  pins : ∀ b, frequent F c (D b) R L
  moves : ∀ b, regularBin e δ F c (D b) R h
  count : (moving F c D R).card ≤ K

variable [Fintype J]

def spoiled (S : Finset (Coord n)) (z : State J n) (L : ℕ) (a r : ℝ) :=
  fails F c S (allGuards D L) (fun b => (D b).indices) z a r

variable {D} {e δ R} {S : Finset (Coord n)} {z : State J n} {K L h : ℕ} {a r : ℝ}

theorem few (hr : r ≤ 2^K) (hn : ¬spoiled F c D S z L a r) :
    (changes F c S z).card ≤ K := by
  by_contra! he
  exact hn (.inr (.inl (hr.trans (pow_le_pow_right₀ (by norm_num) he.le))))

theorem recover (hd : Layout S D) (hl : legal e δ S z R) (hr : r ≤ 2^K)
    (he : h+1 ≤ L) (hn : ¬spoiled F c D S z L a r)
    (hp : ¬deficient F c S (allBlocks D L) (future h) z (recordOf F R c)) :
    ordinary e δ F c D R K L h := by
  have h₁ (b : B) : frequent F c (D b) R L :=
    often F c _ _ (by omega) (T := allBlocks D L)
      (fun _ ht => mem_biUnion.mpr ⟨b,mem_univ _,ht⟩) (fun hm => hp (.inl hm))
  refine ⟨h₁,?_,(hd.n_moving F c hl).trans (few F c hr hn)⟩
  intro b
  apply recognizes F c _ hl (hd.sub b) he (h₁ b) (fun hm => hp (.inr hm))
  · intro i hi hg
    exact hn (.inr (.inr (.inl ⟨i,hi,.inr (mem_biUnion.mpr ⟨b,mem_univ _,hg⟩)⟩)))
  exact lt_of_not_ge fun hc => hn (.inr (.inr (.inr ⟨b,hc⟩)))

end AH.Census.Group
