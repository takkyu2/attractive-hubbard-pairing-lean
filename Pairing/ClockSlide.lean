module

public import Pairing.OrdinaryLaw
public import Pairing.OrderedBin

/-! # An offset partition with the same slab and sampling costs -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {B : Type} [Fintype B] {S : Finset (Coord n)} {D : B → Bin n}
  {b : Bin n} {q L K h : ℕ} {v u w : Fin (side n)}

def slideTime (S : Finset (Coord n)) (q : ℕ) := S.image fun i : Coord n => i + (q:Coord n)

def Bin.later (b : Bin n) (q : ℕ) : Bin n := ⟨b.start+q,b.len,b.cap⟩

theorem Bin.later_slot (k : ℕ) : (b.later q).slot k = b.slot k + q := by
  simp only [later,slot,cut]
  exact add_right_comm ..

theorem Bin.later_indices : (b.later q).indices = slideTime b.indices q := by
  simp only [indices,slideTime,image_image,Function.comp_def]
  exact image_congr (fun _ _ => later_slot _)

theorem slideTime.mem {i : Coord n} : (i+q) ∈ slideTime S q ↔ i ∈ S := by
  simp [slideTime]

theorem slideTime.card : (slideTime S q).card = S.card :=
  card_image_of_injective _ (fun _ _ => add_right_cancel)

theorem slideTime.rim : border (slideTime S q) = slideTime (border S) q := by
  ext i
  obtain ⟨j,rfl⟩ : ∃ j : Coord n, j + q = i := ⟨i-q,sub_add_cancel ..⟩
  rw [slideTime.mem]
  simp only [border,mem_filter,mem_univ,Census.rim,live,sub_add_cancel]
  simp only [
    show j+q-1 = j-1+q by abel,show j+q+1 = j+1+q by abel,slideTime.mem]

omit [Fintype B] in
theorem Layout.slide (a : Layout S D) (k : ℕ) :
    Layout (slideTime S k) (fun i => (D i).later k) := by
  constructor
  · intro i
    rw [Bin.later_indices]
    exact Finset.image_mono _ (a.sub _)
  intro i j he
  rw [Bin.later_indices,Bin.later_indices]
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact disjoint_left.mp (a.dis _ _ he) hu (slideTime.mem.mp hz')

omit [Fintype B] in
theorem Band.slide {τ E d r : ℝ} (a : Band S (fun _ : Unit => D) τ E d r) (k : ℕ) :
    Band (slideTime S k) (fun _ : Unit => fun i => (D i).later k) τ E d r := by
  refine ⟨?_,?_,fun _ => (a.dis ()).slide k,?_,?_⟩
  · rw [slideTime.rim,slideTime.card]; exact a.rim
  · rw [duration,slideTime.card]; exact a.length
  · intro j i
    rw [Bin.later_indices,duration,slideTime.card]
    exact a.floor j i
  intro j i
  rw [Bin.later_indices,duration,slideTime.card]
  exact a.cap j i

end AH.Census.Group
