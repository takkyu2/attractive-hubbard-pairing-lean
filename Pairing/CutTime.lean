module

public import Pairing.EulerWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two marks on a cyclic mesh -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wire
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k l N n : ℕ}

theorem prod_constant_tail {f : Fin (k+1) → SqR ι} (C T : SqR ι) (h0 : f 0 = C)
    (h : ∀ i : Fin k, f i.succ = T) : (List.ofFn f).prod = C*T^k := by
  rw [List.ofFn_succ,List.prod_cons,h0,show (fun i : Fin k => f i.succ) = fun _ => T from funext h,
    List.ofFn_const,List.prod_replicate]

theorem split_cycle (e : N = k+1+(l+1)) (A B T : SqR ι) (f : Fin N → SqR ι)
    (h : ∀ i, f i = if i.val = 0 then A else if i.val = k+1 then B else T) :
    (List.ofFn f).prod = A*T^k*(B*T^l) := by
  subst N
  rw [List.ofFn_add,List.prod_append]
  congr 1
  · apply prod_constant_tail
    · rw [h]; rfl
    intro i
    rw [h,Fin.val_castLE,Fin.val_succ,ite_eq_right (by omega),ite_eq_right (by omega)]
  apply prod_constant_tail
  · rw [h,Fin.val_natAdd,Fin.val_zero,add_zero,ite_eq_right (by omega),ite_eq_left rfl]
  intro i
  rw [h,Fin.val_natAdd,Fin.val_succ,ite_eq_right (by omega),ite_eq_right (by omega)]

variable {X I W : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {A B : Op X} {t U μ h a D : ℝ}
  {sink source : W → X}

def timed (e : side n = k+1+(l+1)) (hi : Function.Injective sink)
    (hj : Function.Injective source) : Pins n X W where
  first := 0
  last := zIndex n ⟨k+1,by omega⟩
  sep := by
    intro he
    have he' := congrArg ZMod.val he
    rw [ZMod.val_zero,zIndex_val] at he'
    exact Nat.succ_ne_zero k he'.symm
  sink := sink
  source := source
  inj₁ := hi
  inj₂ := hj

theorem raw_split (e : side n = k+1+(l+1)) (hi : Function.Injective sink)
    (hj : Function.Injective source) :
    cycleProd (raw (timed e hi hj) A B δ t U μ h) =
      A * (stepM (H δ t U μ) h)^k * (B * (stepM (H δ t U μ) h)^l) := by
  rw [cycleProd]
  apply split_cycle e
  intro i
  have hz : zIndex n i = 0 ↔ i.val = 0 := by
    constructor
    · intro e; rw [← zIndex_val,e,ZMod.val_zero]
    intro e; change (i.val : Coord n) = 0
    rw [e,Nat.cast_zero]
  have hm : zIndex n i = zIndex n ⟨k+1,by omega⟩ ↔ i.val = k+1 := by
    rw [(zIndex n).injective.eq_iff,Fin.ext_iff]
  simp only [Function.comp_apply,raw,timed,hz,hm,stepM]

def timeTilt (v : X → ℝ) (a : ℝ) (z : Node n X) := v z.2 - a/2 * rad z.1

omit [Fintype X] [Fintype I] in
theorem time_smooth {v : X → ℝ} (ha : 0 ≤ a)
    (hv : ∀ x j, v (near δ x j) - v x ≤ Real.log 2) : Smooth δ (timeTilt (n := n) v a) a := by
  constructor
  · intro u x
    have h1 : (rad (u+1):ℝ) ≤ rad u + 1 := by exact_mod_cast (Planar.rad_step u).1
    have h2 : (rad u:ℝ) ≤ rad (u+1) + 1 := by exact_mod_cast (Planar.rad_step u).2
    simp only [timeTilt]
    rw [abs_le]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 ha]
  intro u x j
  simpa only [timeTilt,sub_sub_sub_cancel_right] using hv x j

omit [Fintype X] [Fintype I] [AddCommGroup X] in
theorem time_gap (e : side n = k+1+(l+1)) (hi : Function.Injective sink)
    (hj : Function.Injective source) {v : X → ℝ} (hv : ∀ i, v (source i) - v (sink i) ≤ -D) (i : W) :
    timeTilt v a ((timed e hi hj).last,source i) - timeTilt v a ((timed e hi hj).first,sink i) ≤
      -(D + a/2 * min ((k:ℝ)+1) ((l:ℝ)+1)) := by
  have h0 : rad (0 : Coord n) = 0 := by simp [rad]
  have h1 : rad ((timed e hi hj).last) = min (k+1) (l+1) := by
    simp only [timed,rad,zIndex_val]
    rw [show side n - (k+1) = l+1 by omega]
  unfold timeTilt
  rw [h1,show (timed e hi hj).first = 0 from rfl,h0,Nat.cast_min]
  push_cast
  linarith only [hv i]

end AH.Wire
