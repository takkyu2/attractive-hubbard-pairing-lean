module

public import Pairing.DiffCycle
public import Pairing.RiseMass
import Mathlib.Tactic.Linarith

/-! # Signed dual edges and their difference constraints -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

abbrev Turn (n : ℕ) := Bond n × Bool

def network (n : ℕ) : Potential.Graph (Site n) (Turn n) where
  src a := if a.2 then head a.1 else tail a.1
  dst a := if a.2 then tail a.1 else head a.1

def signed (u : Field n) (a : Turn n) : ℤ := if a.2 then -u a.1 else u a.1

def rate (u : Field n) (k : Bond n → ℤ) (a : Turn n) : ℤ := k a.1 - signed u a

theorem step_near (t : Turn n) :
    dist ((network n).src t) ((network n).dst t) ≤ 1 := by
  unfold network
  dsimp only
  split
  · rw [dist_symm]; exact unit _
  exact unit _

theorem signed_grad (g : Height n) (t : Turn n) :
    signed (grad n g) t = g ((network n).src t) - g ((network n).dst t) := by
  simp only [network,signed,grad_at]
  split <;> omega

theorem signed_add (u v : Field n) (t : Turn n) : signed (u+v) t = signed u t + signed v t := by
  simp only [signed,Pi.add_apply]
  split <;> omega

theorem signed_sub (u v : Field n) (t : Turn n) : signed (u-v) t = signed u t - signed v t := by
  simp only [signed,Pi.sub_apply]
  split <;> omega

theorem signed_le (u : Field n) (t : Turn n) : signed u t ≤ |u t.1| := by
  rw [signed]
  split
  · exact neg_le_abs _
  exact le_abs_self _

theorem fits_iff (u : Field n) (k : Bond n → ℤ) (g : Height n) :
    (network n).fits (rate u k) g ↔ ∀ e, |u e + grad n g e| ≤ k e := by
  simp only [Potential.Graph.fits,rate,← signed_grad,le_sub_iff_add_le,add_comm (signed (grad _ _) _),
    ← signed_add]
  constructor
  · intro ha e
    have h₁ := ha (e,false)
    have h₂ := ha (e,true)
    simp only [signed,Pi.add_apply,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
    exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩
  exact fun h t => (signed_le (u+grad n g) t).trans (h _)

def limits (S : Finset (Bond n)) (h : ℕ) (e : Bond n) : ℤ :=
  if e ∈ S then 0 else h

theorem limits_iff : (∀ e, |u e| ≤ limits S h e) ↔
    (∀ e ∈ S, u e = 0) ∧ ∀ e ∉ S, (u e).natAbs ≤ h := by
  simp only [limits,abs_int]
  constructor
  · intro hh
    constructor
    · intro e he
      have ht := hh e
      rw [ite_eq_left he] at ht
      omega
    intro e he
    have ht := hh e
    rw [ite_eq_right he] at ht
    omega
  rintro ⟨hf,ha⟩ e
  split
  · rw [hf e ‹_›]; simp
  exact Int.ofNat_le.mpr (ha e ‹_›)

end AH.Park
