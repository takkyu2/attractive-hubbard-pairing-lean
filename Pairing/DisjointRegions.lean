module

public import Pairing.AdmissiblePath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Independent jump-counting fields in separated observation regions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Wire

variable {J X I C : Type} [Fintype C] [Fintype J] [AddCommGroup X]
  (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (z w : Fock J)

def apart := ∀ (a : Arc X I) (j l : J), touches δ (e j) a → touches δ (e l) a → F j = F l

def calm := ∀ j, F j = c → diffAt z j = 0

def equal := ∀ j, F j = c → diffAt z j = diffAt w j

def level (g : ℝ) (k : C → ℝ) := if calm F c z then 1 else k c / g

def field (g : ℝ) (k : C → ℝ) :=
  if equal F c z w then 1 else if calm F c z ∨ calm F c w then k c else g

def localBill (g : ℝ) (k : C → ℝ) :=
  if calm F c z then (k c)^2/g else g

def weight (g : ℝ) (k : C → ℝ) := ∏ c, level F c z g k

def charge (g : ℝ) (k : C → ℝ) := ∏ c, field F c z w g k

variable {F z w} {s : Bool} {a : Arc X I} {g : ℝ} {k : C → ℝ}

omit [Fintype J] [Fintype C] in
theorem fixed (h : agrees e z w s (dst δ a) (src δ a))
    {j : J} (hn : ¬ touches δ (e j) a) : diffAt z j = diffAt w j := by
  have hd : dst δ a ≠ e j := fun h => hn (Or.inl h.symm)
  have ht : src δ a ≠ e j := fun h => hn (Or.inr h.symm)
  exact sub_eq_zero.mp (by simpa [pin,hd,ht] using (h j).2)

omit [Fintype J] [Fintype C] in
theorem one_change (ha : apart e δ F)
    (h : agrees e z w s (dst δ a) (src δ a)) (hz : z ≠ w) :
    ∃ j, touches δ (e j) a ∧ ¬equal F (F j) z w ∧ (∀ c, c ≠ F j → equal F c z w) := by
  obtain ⟨j,hj⟩ := must_change e h hz
  have hne : diffAt z j ≠ diffAt w j :=
    sub_ne_zero.mp ((h j).2 ▸ mul_ne_zero
      (show sign s ≠ 0 by cases s <;> simp [sign]) (sub_ne_zero.mpr hj))
  have ht : touches δ (e j) a := of_not_not (fun he => hne (fixed e δ h he))
  refine ⟨j,ht,fun h => hne (h j rfl),?_⟩
  intro c hc l hl
  exact fixed e δ h (fun hv => hc (hl.symm.trans (ha a l j hv ht)))

omit [Fintype J] [Fintype C] in
theorem paired_left (h : equal F c z w) : calm F c z ↔ calm F c w :=
  ⟨fun hz j hj => (h j hj).symm.trans (hz j hj),fun hw j hj => (h j hj).trans (hw j hj)⟩

omit [Fintype J] [Fintype C] in
theorem constant_bill (h : equal F c z w) (g : ℝ) (k : C → ℝ) :
    field F c z w g k * level F c w g k = level F c z g k := by
  simp only [field,h,ite_true,one_mul,level,paired_left c h]

omit [Fintype C] [Fintype J] in
theorem changing_bill (h : ¬ equal F c z w) (hg : 0 < g) (k : C → ℝ) :
    field F c z w g k * level F c w g k = localBill F c z g k * level F c z g k := by
  unfold field level localBill
  have he : ¬ (calm F c z ∧ calm F c w) :=
    fun h' => h (fun j hj => (h'.1 j hj).trans (h'.2 j hj).symm)
  split_ifs <;> first | (exfalso; tauto) | field_simp

omit [Fintype J] in
theorem exact_rate (ha : apart e δ F) (h : agrees e z w s (dst δ a) (src δ a))
    (hz : z ≠ w) (hg : 0 < g) (k : C → ℝ) :
    ∃ j, touches δ (e j) a ∧ charge F z w g k * weight F w g k =
      localBill F (F j) z g k * weight F z g k := by
  obtain ⟨j,hj,he,ho⟩ := one_change e δ ha h hz
  refine ⟨j,hj,?_⟩
  rw [charge,weight,weight,← prod_mul_distrib,← mul_prod_erase _ _ (mem_univ (F j)),
    changing_bill _ he hg,← mul_prod_erase _ (fun c => level F c z g k) (mem_univ (F j)),mul_assoc]
  exact congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun c hc =>
    constant_bill _ (ho c (mem_erase.mp hc).1) _ _))

end AH.Census.Group
