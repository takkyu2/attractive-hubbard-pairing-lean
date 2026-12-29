module

public import Pairing.TrialShape
public import Pairing.CompactTrial
public import Pairing.SeedGain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Trial insertion in the plateau of a larger divider -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open Spectral Cell Split Copy

def Quiet {Z : Type} [Fintype Z] (v : Ket Z) (z : Z) := b z*v = 0

structure Feasible {I Z : Type} [Fintype I] [Fintype Z] [AddCommGroup Z]
    (η : I → Z) (ν M : ℝ) (v : Ket Z) : Prop where
  paired : Paired v
  unit : AH.mass v = 1
  gain : 2*bracket v (pairK η) - ν/2*bracket v (double Z) ≤ -reward Z ν M

variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
  {δ : I → X} {s n : ℕ} [NeZero s] [NeZero n] (g : Grid δ n) {ν M : ℝ}
local notation "Y" => Torus I (4*s)
local notation "ε" => @axis I (4*s)

omit [NeZero n] in
theorem rim_of_zero (hw : 4*s ≤ n) (x : X) {v : Ket Y}
    (hh : ∀ y : Y, taperFn s y = 0 → Quiet v y) :
    Rim δ ε (box g (4*s) x) v := by
  have ht := NeZero.pos s
  have he (y : Y) (i : I) (hn : box g (4*s) x y + δ i ≠ box g (4*s) x (y+ε i)) :
      Quiet v y ∧ Quiet v (y+ε i) := by
    have hl : ¬(y i).val+1 < 4*s := fun h => hn (box_step g (by omega) x y i h).symm
    obtain ⟨ha,hb⟩ := box_wrap (by omega) y i hl
    have h₁ : depth s y = 0 := depth_face (i := i) (.inr ha.ge)
    have h₂ : depth s (y+ε i) = 0 := depth_face (i := i) (.inl hb)
    exact ⟨hh _ (by simp [taperFn,angle,h₁]),hh _ (by simp [taperFn,angle,h₂])⟩
  refine ⟨box_inj g hw x,fun y i hn => (he y i hn).1,?_⟩
  intro y i hn
  have hl : box g (4*s) x (y-ε i) + δ i ≠ box g (4*s) x (y-ε i+ε i) := by
    rw [sub_add_cancel]
    exact fun e => hn (by rw [← e,add_sub_cancel_right])
  have hh' := (he _ i hl).2
  rw [sub_add_cancel] at hh'
  exact hh'

omit [NeZero n] in
theorem box_trial (hd : Fintype.card I ≤ 3) (hw : 4*s ≤ n)
    (hf : Profiled I (4*s) ν M) (hv : 0 < ν) (hm : 1 ≤ M)
    (hs : 10000000 ≤ ν*(s:ℝ)^2) (x : X) :
    ∃ v : Ket Y, Feasible ε ν M v ∧ Rim δ ε (box g (4*s) x) v := by
  obtain ⟨f,hf⟩ := hf
  have hn := NeZero.pos s
  let p := fun y : Y => Real.cos (angle s y)
  have hp (y : Y) : (p y)^2+(taperFn s y)^2 = 1 := by
    rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have hg (y : Y) (i : I) : (taperFn s y - taperFn s (y+ε i))^2 ≤ ν/1000000 := by
    apply (le_add_of_nonneg_right (sq_nonneg _)).trans ((energy_step le_rfl y i).trans ?_)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hs]
  obtain ⟨v,h₀,h₁,h₂,h₃⟩ := compact hf (axis_simple _ _ (by omega)) hd hv hm hp
    (taper_sum hd) hg
  exact ⟨v,⟨h₀,h₁,h₃⟩,rim_of_zero g hw x h₂⟩

variable [Fintype X] {w : ℕ} [NeZero w]
def interior (g : Grid δ n) (w : ℕ) (x : X) := x+g.lay (step n w (core I))

omit [Fintype X] [Nonempty I] [NeZero n] in
theorem contained (x : X) (y : Torus I w) :
    box g w (interior g w x) y ∈ univ.image (box g (4*w) x) :=
  mem_image.mpr ⟨pack (core I,y),mem_univ _,box_pack g x (core I) y⟩

omit [NeZero n] in
theorem flat_hole (hw : 4*w ≤ n) (x : X) {C : Iso X (Torus I (4*w))}
    (d : Divider (box g (4*w) x) (sink g w x) (residue g w x) C) :
    Cleared (box g w (interior g w x)) C := by
  intro y
  have hp : 0 < (w:ℝ) := by exact_mod_cast NeZero.pos w
  rw [d.outer,interior,← box_pack,residue,angle,coord_box,full_depth hw,
    show Real.pi/(2*w)*w = Real.pi/2 by field_simp,Real.cos_pi_div_two,zero_smul]

end AH.Seed
