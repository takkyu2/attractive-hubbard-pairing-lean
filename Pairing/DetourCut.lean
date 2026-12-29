module

public import Pairing.DetourChart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A real flow suffices to produce a crossing on the allowed bonds -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Detour
open QXY QXY.Ray QXY.Dipole Park

variable {n : ℕ} {a b x y z : Site n} {e : Bond n} {p : Stream n}
  {A B U V P Q : Finset (Site n)} {R S T W : Finset (Bond n)}

theorem translate_sum (p : Stream n) (f : Site n → ℝ) (d : Bool) :
    ∑ x : Site n, p (x-step d,d) * f x = ∑ x : Site n, p (x,d) * f (tip (x,d)) := by
  have he := Equiv.sum_comp (Equiv.subRight (step d : Site n))
    (fun x : Site n => p (x,d) * f (tip (x,d)))
  simpa [tip] using he

theorem pairing (p : Stream n) (f : Site n → ℝ) :
    ∑ x, source x p * f x = ∑ e, p e * (f e.1 - f (tip e)) := by
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [source,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_bool,add_mul,sub_mul,
    mul_sub,sum_sub_distrib,sum_add_distrib,translate_sum]
  ring

def Joins (S : Finset (Bond n)) (a b : Site n) :=
  ∀ f : Site n → ℝ, (∀ e ∈ S, f e.1 = f (tip e)) → f a = f b

theorem sent.join (hp : sent p a b) (hs : ∀ e, p e ≠ 0 → e ∈ S) : Joins S a b := by
  intro f hf
  have h := pairing p f
  have hz : (∑ e, p e * (f e.1 - f (tip e))) = 0 :=
    sum_eq_zero fun e _ => by
      by_cases he : p e = 0
      · rw [he,zero_mul]
      rw [hf _ (hs e he),sub_self,mul_zero]
  rw [hz] at h
  unfold sent at hp
  simpa [hp,unitAt,bit,sub_mul,sum_sub_distrib,ite_mul,sub_eq_zero] using h

theorem detour (hp : sent p a b) (ha : far (Park.ends S) a) (hb : far (Park.ends S) b) :
    Joins (usable p S) a b :=
  (hp.bypass S).join (fun _ => confined hp ha hb)

def exterior (U : Finset (Site n)) (S : Finset (Bond n)) :=
  S.filter fun e => e.1 ∉ U ∧ tip e ∉ U

def rim (U : Finset (Site n)) (e : Bond n) := ¬ (e.1 ∈ U ↔ tip e ∈ U)

theorem Joins.outside (h : Joins S a b) (ha : a ∉ U) (hb : b ∉ U)
    (hs : ∀ e ∈ S, ¬ rim U e) : Joins (exterior U S) a b := by
  intro f hf
  have he := h (fun z => if z ∈ U then 0 else f z) (fun e he => by
    have hh := not_not.mp (hs e he : ¬¬(e.1 ∈ U ↔ tip e ∈ U))
    by_cases hu : e.1 ∈ U
    · rw [ite_eq_left hu,ite_eq_left (hh.mp hu)]
    have hv := mt hh.mpr hu
    rw [ite_eq_right hu,ite_eq_right hv]
    exact hf e (mem_filter.mpr ⟨he,hu,hv⟩))
  simpa [ha,hb] using he

end AH.Detour
