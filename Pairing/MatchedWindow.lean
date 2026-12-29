module

public import Pairing.ObservedEdge

/-! # Unique local pairing of intervals with a common empty subwindow -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {J C X I : Type} [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C}
  {b : Bin n} {R : Tape n J} {k h : ℕ} {a : Arc X I} {u v : Bits J}
  {j : J} {l r : ℕ} {p : Bool}

theorem Passage.single (hp : Passage e δ F c b R k a u v) (hr : room F c b R k h)
    {i : J} (hj : F j = c) (hi : F i = c) (hx : Switch b R j p l r)
    {l' r' : ℕ} (hx' : Switch b R i p l' r') : j = i ∧ l = l' ∧ r = r' := by
  have he : j = i := by
    apply e.injective
    rcases hp.detect hr hj hx with ⟨ha,hv⟩|⟨ha,hv⟩ <;>
      rcases hp.detect hr hi hx' with ⟨hb,hq⟩|⟨hb,hq⟩ <;>
      first | exact ha.trans hb.symm | simp_all
  subst i
  exact ⟨rfl,(hp.unique hr hj hx hx').1,(hp.unique hr hj hx hx').2.1⟩

def regularBin (e : J ↪ X) (δ : I → X) (F : J → C) (c : C)
    (b : Bin n) (R : Tape n J) (h : ℕ) :=
  stays F c b R ∨ ∃ k a u v, room F c b R k h ∧ Passage e δ F c b R k a u v

theorem regularBin.unambiguous (hb : regularBin e δ F c b R h) {i : J}
    (hj : F j = c) (hi : F i = c) (hx : Switch b R j p l r)
    {l' r' : ℕ} (hx' : Switch b R i p l' r') : j = i ∧ l = l' ∧ r = r' := by
  rcases hb with hs|⟨k,a,u,v,hr,hp⟩
  · exact (holds hs hj ⟨_,_,_,hx⟩).elim
  exact hp.single hr hj hi hx hx'

theorem regularBin.partner (hb : regularBin e δ F c b R h)
    (hs : Simple δ) (hj : interior e δ F c j) (hx : Switch b R j p l r) :
    ∃ i l' r', F i = c ∧ i ≠ j ∧ Switch b R i (!p) l' r' ∧
      max l l' + h + 1 < min r r' ∧
      (∃ a : Arc X I, e j = dst δ a ∧ e i = src δ a) ∧
      ∀ i' l₀ r₀, F i' = c → Switch b R i' (!p) l₀ r₀ → i' = i ∧ l₀ = l' ∧ r₀ = r' := by
  rcases hb with ht|⟨k,a,u,v,hr,hp⟩
  · exact (holds ht hj.1 ⟨_,_,_,hx⟩).elim
  have hd : dst δ a ≠ src δ a := by
    rcases a with ⟨⟨x,i⟩,d⟩
    cases d <;> simp [src,dst,hs.nz]
  have he : ∃ i, F i = c ∧ i ≠ j ∧ u i = !p ∧ v i = !u i ∧
      ∃ a : Arc X I, e j = dst δ a ∧ e i = src δ a := by
    rcases hp.detect hr hj.1 hx with ⟨ha,hq⟩|⟨ha,hq⟩
    · obtain ⟨i,hi,hb⟩ := (hj.2 a (.inl ha)).2
      obtain ⟨h₁,h₂⟩ := hp.right_end hi hb hd
      exact ⟨i,hi,fun h => hd (ha.symm.trans ((congrArg e h).symm.trans hb)),by simp [h₁,hq],by simp [h₁,h₂],a,ha,hb⟩
    obtain ⟨i,hi,hb⟩ := (hj.2 a (.inr ha)).1
    obtain ⟨h₁,h₂⟩ := hp.left_end hi hb hd
    exact ⟨i,hi,fun h => hd (hb.symm.trans ((congrArg e h).trans ha)),by simp [h₁,hq],by simp [h₁,h₂],
      rev a,by simpa using ha,by simpa using hb⟩
  obtain ⟨i,hi,hn,hu,hv,hb⟩ := he
  obtain ⟨l',r',hx'⟩ := hp.realize hr hi hv
  rw [hu] at hx'
  obtain ⟨h₁,h₂,_⟩ := hp.describe hr hj.1 hx
  obtain ⟨h₃,h₄,_⟩ := hp.describe hr hi hx'
  exact ⟨i,l',r',hi,hn,hx',by omega,hb,fun _ _ _ hi' hm => hp.single hr hi' hi hm hx'⟩

end AH.Census.Group
