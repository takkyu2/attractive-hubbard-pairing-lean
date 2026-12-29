module

public import Pairing.SheetAll
import Mathlib.Tactic.Abel

/-! # Inserting a total current after conditioning only on frozen bonds and centers -/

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

open Tie (Dial Kit)
variable {G : Dial (Bond n)} {a₀ : Field n} {M : Medium n} {L₀ : Gauge p}

variable {B₀ C₀ : Field n → Prop} {γ : ℝ}

def Gauge.translate (L : Gauge p) (a₀ : Field n) : Gauge p where
  W w := L.W (realFlow a₀+w)
  rotate f w := by dsimp only; rw [← add_assoc,L.rotate f _]
  one w := by rw [← add_assoc,L.one]

def reaches (p : Field n) (k : ℤ) (A₀ B₀ : Field n → Prop) :=
  ∀ z, A₀ z → ∀ g, B₀ (z+(k • p + grad n g))

theorem reaches.to_leaf (ha : reaches p k A₀ B₀)
    (hu : Leaf m h F R p (fun z => A₀ (a₀+z)) k u) : B₀ (a₀+u) := by
  obtain ⟨z,hz,_,_,⟨g,hg⟩,_⟩ := hu
  have he := ha (a₀+z) hz g
  rwa [← hg,show a₀ + z + (u - z) = a₀ + u by abel] at he

theorem pay_fixed (T : Trial (realFlow p) bgt) (L : Gauge p) (hr : Ready G γ)
    (ha : ∀ z, A₀ z → L.W (realFlow z) = 0)
    (hp : ∀ e, (p e).natAbs ≤ 2)
    (hb : reaches p 1 A₀ B₀) (hc : reaches p (-1) A₀ C₀)
    (F : Finset (Bond n)) (a₀ : Field n) :
    (∑' u, mass G (F,a₀,u) * bit (A₀ (a₀+u)) * benefit T G.m G.h F u) ≤
      (∑' u, mass G (F,a₀,u) * bit (B₀ (a₀+u))) + ∑' u, mass G (F,a₀,u) * bit (C₀ (a₀+u)) := by
  have ha' (u : Field n) (hu : A₀ (a₀+u)) : (L.translate a₀).W (realFlow u) = 0 := by
    simpa only [real_add,Gauge.translate] using ha _ hu
  have hw : Weight (onField (heat G hr.soft F a₀)) := heat_weight ..
  have he := pay_all (F := F) (A₀ := fun u => A₀ (a₀+u))
    (B₀ := fun u => B₀ (a₀+u)) (C₀ := fun u => C₀ (a₀+u))
    T (L.translate a₀) hw ha' hr.positive hr.capacity hp
      (fun _ _ hu => hb.to_leaf hu) (fun _ _ hu => hc.to_leaf hu)
  have hu (H : Field n → Prop) (u : Field n) := masked hr.soft F a₀ u (fun v => H (a₀+v))
  simp only [hu A₀,hu B₀,hu C₀,mul_assoc (factor G F a₀),tsum_mul_left,← mul_add (factor G F a₀)]
  exact mul_le_mul_of_nonneg_left he (hr.factor_nn _ _)

end AH.Park
