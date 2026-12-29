module

public import Pairing.LocalTilt
public import Pairing.DressedEdge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two successive sets of bonds that enter a local comparison -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation

variable {X I : Type} [AddCommGroup X] (δ : I → X)

def tail (e : X × I) := e.1 + δ e.2

theorem ends (h : Simple δ) (e : X × I) : e.1 ≠ tail δ e :=
  (h.distinct δ e.1 (e.2,false)).symm

theorem free_end (h : Simple δ) {e g : X × I} (hne : e ≠ g) :
    (e.1 ≠ g.1 ∧ e.1 ≠ tail δ g) ∨ (tail δ e ≠ g.1 ∧ tail δ e ≠ tail δ g) := by
  by_contra! hc
  have he : e.1 = g.1 ∨ e.1 = tail δ g := by tauto
  have hf : tail δ e = g.1 ∨ tail δ e = tail δ g := by tauto
  rcases he with he|he <;> rcases hf with hf|hf
  · exact ends δ h e (he.trans hf.symm)
  · have hh : offset δ (e.2,false) = offset δ (g.2,false) := by
      unfold tail at hf
      rw [he] at hf
      exact add_left_cancel hf
    exact hne (Prod.ext he (congrArg Prod.fst (h.inj hh)))
  · have hh : offset δ (e.2,false) = offset δ (g.2,true) := by
      change δ e.2 = -δ g.2
      unfold tail at he hf
      rw [he,add_assoc,eq_comm,left_eq_add] at hf
      exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans hf)
    exact Bool.false_ne_true (congrArg Prod.snd (h.inj hh))
  · exact ends δ h e (he.trans hf.symm)

variable [Fintype I]

def touching (S : Finset X) : Finset (X × I) :=
  (S ×ˢ univ) ∪ (S ×ˢ (univ : Finset I)).image (fun p => (p.1-δ p.2,p.2))

def collar (S : Finset X) := S ∪ (touching δ S).image Prod.fst ∪ (touching δ S).image (tail δ)

variable {S : Finset X} {e : X × I}

theorem mem_touch : e ∈ touching δ S ↔ e.1 ∈ S ∨ tail δ e ∈ S := by
  rcases e with ⟨x,i⟩
  simp [touching,tail,sub_eq_iff_eq_add,and_assoc,and_comm]

theorem collar_sub (S : Finset X) : S ⊆ collar δ S :=
  subset_union_left.trans subset_union_left

theorem collar_inc (h : e ∈ touching δ S) :
    insert e.1 (insert (tail δ e) S) ⊆ collar δ S := by
  apply insert_subset
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.fst h))
  apply insert_subset
  · exact mem_union_right _ (mem_image_of_mem _ h)
  exact collar_sub ..

theorem touch_sub (S : Finset X) : touching δ S ⊆ touching δ (collar δ S) := by
  intro e he
  rw [mem_touch] at he ⊢
  exact he.imp (fun h => collar_sub δ S h) (fun h => collar_sub δ S h)

theorem touch_size (hd : Fintype.card I ≤ 3) (S : Finset X) :
    (touching δ S).card ≤ 6*S.card := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add_left card_image_le _).trans
  simp only [card_product,card_univ]
  nlinarith only [Nat.mul_le_mul_left S.card hd]

theorem collar_size (hd : Fintype.card I ≤ 3) (S : Finset X) :
    (collar δ S).card ≤ 13*S.card := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (card_union_le ..) card_image_le).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_left card_image_le _) _).trans
  have := touch_size δ hd S
  omega

variable [Fintype X] {A : Op X}

theorem cut_link (ha : Away S A) (he : e ∉ touching δ S) :
    Commute A (link e.1 (tail δ e)) := by
  rw [mem_touch,not_or] at he
  have h := ha _ he.1
  have k := ha _ he.2
  have j (s : Bool) : Commute A (jump s e.1 (tail δ e)) :=
    ((h s).2.mul_right (k s).1).add_right ((k s).2.mul_right (h s).1)
  exact (j _).add_right (j _)

def edgeWeight (w : Arc X I → ℝ) (e : X × I) := w (e,false)

theorem walk_link {w : Arc X I → ℝ} (h : ∀ e, w (rev e) = w e) :
    walk δ w = ∑ e : X × I, edgeWeight w e • link e.1 (tail δ e) := by
  rw [walk,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  have hh : w (e,true) = w (e,false) := h (e,false)
  rw [Fintype.sum_bool,hh,← smul_add,edgeWeight]
  congr 1
  simp only [link,bond,jump,tail,dst,src,Bool.false_eq_true,↓reduceIte]
  abel

theorem local_walk {w : Arc X I → ℝ} (h : ∀ e, w (rev e) = w e) (ha : Away S A) :
    ad (walk δ w) A =
      ∑ e ∈ touching δ S, edgeWeight w e • ad (link e.1 (tail δ e)) A := by
  rw [walk_link δ h,ad_sum]
  simp only [ad_smul]
  refine (sum_subset (subset_univ _) ?_).symm
  intro e _ he
  rw [ad,(cut_link δ ha he).eq,sub_self,smul_zero]

end AH.Effective
