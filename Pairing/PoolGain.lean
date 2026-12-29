module

public import Pairing.MistPool
public import Pairing.ScanCover
public import Pairing.SheetTags

/-! # Least possible prize over all masks allowed by a given defect set -/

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

variable {Ω : Type} {μ : Mean Ω} {dials : Ω → Dial (Bond n)} {tags₀ : Ω → Field n}

theorem least_exists (T : Trial w bgt) (F : Finset (Bond n)) :
    ∃ X ⊆ buffer F, ∀ Y ⊆ buffer F, prize T X ≤ prize T Y := by
  obtain ⟨X,hx,hm⟩ := exists_min_image (buffer F).powerset (prize T)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  exact ⟨X,mem_powerset.mp hx,fun _ hy => hm _ (mem_powerset.mpr hy)⟩

def worst (T : Trial w bgt) (F : Finset (Bond n)) := (least_exists T F).choose
def low (T : Trial w bgt) (F : Finset (Bond n)) := prize T (worst T F)

theorem low_le (T : Trial w bgt) (h : A ⊆ buffer F) : low T F ≤ prize T A :=
  (least_exists T F).choose_spec.2 A h

def premium (T : Trial w bgt) (G : Dial (Bond n)) (u : Field n) := G.pool u (low T)

def Safe (μ : Mean Ω) (dials : Ω → Dial (Bond n)) (tags₀ : Ω → Field n) :=
  Risk.Thin μ (Risk.twice Risk.required) (fun o => ends ((dials o).tailSet (tags₀ o)))

theorem pay_low {U : Ω → Finset (Bond n)}
    (h : Risk.Thin μ Risk.required (fun o => ends (U o))) (T : Trial w bgt) :
    1/2 ≤ μ (fun o => low T (U o)) :=
  (h.all_masks.down (Y := fun o => worst T (U o))
    (fun o => (least_exists T (U o)).choose_spec.1)).gain T

theorem Safe.premium (h : Safe μ dials tags₀)
    (hd : ∀ o, (dials o).δ ≤ Risk.margin Risk.required) (T : Trial w bgt) :
    1/2 ≤ μ (fun o => Park.premium T (dials o) (tags₀ o)) := by
  have hs := Risk.pool_thin (μ := μ) (β := Risk.required) (G := dials) (u := tags₀) h hd
  exact pay_low (U := Prod.snd) hs T

end AH.Park
