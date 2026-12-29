module

public import Pairing.Matched
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Support, orientation and magnitude of each one-colour hop -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Strong

variable {X I : Type} [Fintype X] {x y : X} {a b : Bits X}

theorem transfer_support (h : x ≠ y) (ht : transfer x y a b ≠ 0) :
    a x = true ∧ a y = false ∧ flip y (flip x a) = b := by
  rw [transfer,ft_row,f_entry,flip_off a h.symm] at ht
  by_cases e : flip y (flip x a) = b
  · cases hx : a x <;> cases hy : a y <;> simp_all
  simp [e] at ht

theorem transfer_count (h : x ≠ y) (ht : transfer x y a b ≠ 0) : count a b = 2 :=
  (transfer_support h ht).2.2 ▸ count_flip a h

theorem transfer_unique {z w : X} (h : x ≠ y) (h' : z ≠ w)
    (ht : transfer x y a b ≠ 0) (ht' : transfer z w a b ≠ 0) :
    x = z ∧ y = w := by
  obtain ⟨hx,hy,hxy⟩ := transfer_support h ht
  obtain ⟨hz,hw,hzw⟩ := transfer_support h' ht'
  have hxw : x ≠ w := fun e => by rw [e,hw] at hx; contradiction
  have hyz : y ≠ z := fun e => by rw [e,hz] at hy; contradiction
  constructor
  · by_contra hxz
    have e := congrFun (hxy.trans hzw.symm) x
    rw [flip_off _ h,flip_at,hx,flip_off _ hxw,flip_off _ hxz,hx] at e
    contradiction
  by_contra hyw
  have e := congrFun (hxy.trans hzw.symm) y
  rw [flip_at,flip_off _ h.symm,hy,flip_off _ hyw,flip_off _ hyz,hy] at e
  contradiction

def atom (x : X) : Bits X := fun y => if y = x then true else false

theorem transfer_atom (h : x ≠ y) :
    (transfer x y (atom x) (atom y))^2 = 1 := by
  have e : flip y (flip x (atom x)) = atom y := by
    funext z
    by_cases hz : z = y
    · subst z; rw [flip_at,flip_off _ h.symm]; simp [atom,h.symm]
    rw [flip_off _ hz]
    by_cases he : z = x
    · subst z; rw [flip_at]; simp [atom,h]
    rw [flip_off _ he]
    simp [atom,hz,he]
  rw [transfer,ft_row,f_entry,ite_eq_left (show atom x x = true by simp [atom]),
    flip_off _ h.symm,ite_eq_right (show atom x y ≠ true by simp [atom,h.symm]),
    ite_eq_left e,mul_one,mul_pow,sq,sq,phase_sq,phase_sq,one_mul]

variable [AddCommGroup X] {δ : I → X}

omit [Fintype X] in
theorem arc_distinct (hs : Simple δ) (a : Arc X I) : dst δ a ≠ src δ a := by
  rcases a with ⟨⟨z,j⟩,b⟩
  cases b <;> simp [src,dst,hs.nz,Ne.symm]

omit [Fintype X] in
theorem arc_unique (hs : Simple δ) {e g : Arc X I}
    (he : dst δ e = dst δ g) (hf : src δ e = src δ g) : e = g := by
  have h (l : Arc X I) : dst δ l - src δ l = offset δ (l.1.2,l.2) := by
    rcases l with ⟨⟨_,_⟩,b⟩
    cases b <;> simp [dst,src,offset]
  have hi := hs.inj ((h e).symm.trans ((congrArg₂ (· - ·) he hf).trans (h g)))
  rcases e with ⟨⟨v,j⟩,b⟩
  rcases g with ⟨⟨w,k⟩,c⟩
  simp only [Prod.mk.injEq] at hi
  obtain ⟨rfl,rfl⟩ := hi
  cases b <;> simp_all [dst,src]

def edge (δ : I → X) (e : Arc X I) := transfer (dst δ e) (src δ e)

theorem sole (hs : Simple δ) {e g : Arc X I}
    (he : edge δ e a b ≠ 0) (hg : edge δ g a b ≠ 0) : e = g :=
  let h := transfer_unique (arc_distinct hs e) (arc_distinct hs g) he hg
  arc_unique hs h.1 h.2

end AH.Strong
