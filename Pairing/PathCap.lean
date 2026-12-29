module

public import Pairing.PathLeaf
import Mathlib.Tactic.Abel

/-! # Uniform capacity in both translated leaves when the endpoints are clear -/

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

def mask (R : Finset (Bond n)) := cloud 6 (ends R)

theorem mask_contains (R : Finset (Bond n)) : ends R ⊆ mask R := by
  intro z hz
  refine rich.into (P := {z}) ⟨singleton_link z,?_⟩ (mem_singleton_self _)
  simp [inter_eq_left.mpr (singleton_subset_iff.mpr hz)]

theorem Leaf.restore (hu : Leaf m h F R p A₀ k u) (hh : 0 < h) (hm : 1000000*h ≤ m)
    (hv : Shift R p k v) (hb : ∀ e, (v e).natAbs ≤ 10) : works m h F u := by
  obtain ⟨a,_,hw,rfl,hs⟩ := hu
  obtain ⟨b,he,hb'⟩ := read_base hw
  obtain ⟨g,hg,hg'⟩ := he.pinned
  obtain ⟨f,hf,hf'⟩ := hs.factor hv
  have hz : u = b+v+grad n (g+f) := by
    rw [map_add,← show (u-a)-v = grad n f from sub_eq_of_eq_add' hf,← show a-b = grad n g from
      sub_eq_of_eq_add' hg]
    abel
  exact hz.symm ▸ hb'.move hh hm hb hv.2
    (g := g+f) (fun e hd => by rw [map_add,Pi.add_apply,hg' e hd,hf' e hd,add_zero])

theorem Leaf.capacity (hu : Leaf m h F R p A₀ k u) (hh : 0 < h) (hm : 1000000*h ≤ m)
    (T : Trial (realFlow p) bgt) (hp : ∀ e, (p e).natAbs ≤ 2)
    (h₁ : 0 ∉ mask R) (h₂ : T.point ∉ mask R) (hk : k = 1 ∨ k = -1) :
    works m h F u := by
  obtain ⟨f,hf,he⟩ := avoid p T hp h₁ h₂
  have hv : Shift R p 1 (p+grad n f) := ⟨⟨f,by rw [one_smul]⟩,hf⟩
  rcases hk with rfl|rfl
  · exact hu.restore hh hm hv he
  exact hu.restore hh hm hv.neg (fun e => by rw [Pi.neg_apply,Int.natAbs_neg]; exact he e)

end AH.Park
