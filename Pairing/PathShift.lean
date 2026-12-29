module

public import Pairing.PathLocal
public import Pairing.PathBuild
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Group of integer insertions with zero increment on the read set -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

variable {w : Stream n} {bgt : ℝ}

variable {k l : ℤ} {f : Height n} {q : Field n} {A₀ : Field n → Prop}

def Shift (R : Finset (Bond n)) (p : Field n) (k : ℤ) (u : Field n) :=
  (∃ f, u = k • p + grad n f) ∧ (∀ e ∈ R, u e = 0)

theorem Shift.zero (R : Finset (Bond n)) (p : Field n) : Shift R p 0 0 :=
  ⟨⟨0,by simp⟩,fun _ _ => rfl⟩

theorem Shift.add (hu : Shift R p k u) (hv : Shift R p l v) : Shift R p (k+l) (u+v) := by
  refine ⟨?_,fun e he => by rw [Pi.add_apply,hu.2 e he,hv.2 e he,add_zero]⟩
  obtain ⟨a,ha⟩ := hu.1
  obtain ⟨b,hb⟩ := hv.1
  exact ⟨a+b,by rw [ha,hb,map_add,add_smul,add_add_add_comm]⟩

theorem Shift.neg (hu : Shift R p k u) : Shift R p (-k) (-u) := by
  refine ⟨?_,fun e he => by rw [Pi.neg_apply,hu.2 e he,neg_zero]⟩
  obtain ⟨a,ha⟩ := hu.1
  exact ⟨-a,by rw [ha,map_neg,neg_smul,neg_add]⟩

theorem Shift.factor (hu : Shift R p k u) (hv : Shift R p k v) :
    ∃ g, u = v + grad n g ∧ ∀ e ∈ R, grad n g e = 0 := by
  obtain ⟨⟨g,hg⟩,he⟩ := hu.add hv.neg
  rw [add_neg_cancel,zero_smul,zero_add] at hg
  exact ⟨g,by rw [← hg]; abel,fun e h => by rw [← hg]; exact he _ h⟩

theorem Shift.multiply (hu : Shift R p 1 u) (k : ℤ) : Shift R p k (k • u) := by
  refine ⟨?_,fun e he => by rw [Pi.smul_apply,hu.2 e he,smul_zero]⟩
  obtain ⟨g,hg⟩ := hu.1
  exact ⟨k • g,by rw [hg,one_smul,smul_add,map_zsmul]⟩

theorem Shift.compare (hu : Shift R p k (q-u)) (hv : Shift S p k (q-v))
    (ha : T ⊆ R) (hb : T ⊆ S) : shares T u v := by
  have he : Shift T p k (q-u) := ⟨hu.1,fun _ h => hu.2 _ (ha h)⟩
  have hf : Shift T p k (q-v) := ⟨hv.1,fun _ h => hv.2 _ (hb h)⟩
  obtain ⟨g,hg,h⟩ := hf.factor he
  have hh : u = v + grad n g := by
    rw [show grad n g = (q-v)-(q-u) from (sub_eq_of_eq_add' hg).symm]
    abel
  rw [hh]
  exact shares.rotation v h

theorem real_add (u v : Field n) : realFlow (u+v) = realFlow u + realFlow v := by
  ext e; simp [realFlow]

theorem real_shift (p : Field n) (k : ℤ) (g : Height n) :
    realFlow (k • p + grad n g) = via (realFlow p) k (fun x => (g x:ℝ)) := by
  rw [real_add,convert_grad,via]
  congr 1
  ext e
  simp [realFlow]

end AH.Park
