module

public import Pairing.ClipFull
import Mathlib.Tactic.Linarith

/-! # Small representatives and the read set of a sector -/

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

def anchor (h : ℕ) (F : Finset (Bond n)) (o : Field n) := F ∪ incident (area h o)

def shield (h : ℕ) (F : Finset (Bond n)) (o : Field n) :=
  anchor h F o ∪ incident (cloud 2 (ends (anchor h F o)))

structure Base (m h : ℕ) (F R : Finset (Bond n)) (v : Field n) : Prop where
  small : ∀ e ∉ R, (v e).natAbs ≤ 2*h
  read : shield h F (restrict R v) ⊆ R
  visible : works m h F (restrict R v)

theorem Base.frozen (hv : Base m h F R v) : F ⊆ R :=
  fun _ he => hv.read (mem_union_left _ (mem_union_left _ he))

theorem Base.outer (hv : Base m h F R v) : incident (area h (restrict R v)) ⊆ R :=
  fun _ he => hv.read (mem_union_left _ (mem_union_right _ he))

theorem Base.extend (hv : Base m h F R v) (hh : 0 < h)
    (hp : ∀ e, (p e).natAbs ≤ 10) (hg : ∀ e ∈ R, grad n g e = 0) :
    ∃ f : Height n, (∀ x ∉ area h (v+p+grad n g), f x = g x) ∧
      (∀ e ∈ anchor h F (restrict R v), grad n f e = 0) ∧
      ∀ e, (grad n f e).natAbs ≤ 4*(112000*h) := by
  have ht := combine (g := g) (v := v) hh hp (fun e => or_iff_not_imp_left.mpr
    (fun he => hv.small e fun hn => he (hg e hn)))
  exact clip_height g _ _ (fun _ he => hg _ (hv.read (mem_union_right _ he)))
    (fun _ hx _ hy => ht.slope hh hx hy)

theorem Base.control (hv : Base m h F R v) (hh : 0 < h) (hm : 1000000*h ≤ m)
    (hp : ∀ e, (p e).natAbs ≤ 10) (hp₀ : ∀ e ∈ R, p e = 0)
    {f : Height n} (hf : ∀ e ∈ anchor h F (restrict R v), grad n f e = 0)
    (hs : ∀ e, (grad n f e).natAbs ≤ 4*(112000*h)) (e : Bond n) :
    |v e + p e + grad n (total m h F (restrict R v)) e + grad n f e| ≤ (m:ℤ) := by
  have hw := hv.visible.whole hh (by omega)
  by_cases he : e ∈ anchor h F (restrict R v)
  · have hr := hv.read (mem_union_left _ he)
    have ha := hw.bounded e
    rw [restrict,ite_eq_left hr] at ha
    rw [hp₀ e hr,add_zero,hf e he,add_zero]
    exact ha
  have ht := border_zero hw.support (e := e) (fun ht => he (mem_union_right _ ht))
  rw [ht,add_zero,abs_int]
  have h₁ := hs e
  by_cases hr : e ∈ R
  · have hl : (v e).natAbs ≤ h := by
      by_contra! hn
      have ha : (h:ℤ) < |restrict R v e| := by rw [restrict,ite_eq_left hr,abs_int]; omega
      exact he (mem_union_right _ (incident_iff.mpr (.inl (seed hh ha))))
    rw [hp₀ e hr]
    omega
  have ha := hv.small e hr
  have hu := hp e
  omega

end AH.Park
