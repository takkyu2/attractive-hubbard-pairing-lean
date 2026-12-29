module

public import Pairing.LocalAtom
public import Pairing.ReflectKet
import Mathlib.Tactic.Abel

/-! # Local preparation on the front leg, preserving the entire back leg -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open Tensor Copy Split Effective GibbsTrace

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {j : Y → X}
  (m : Move j) (hj : Function.Injective j) {C : Iso X Z} {S : Finset X}
  {v : Ket Y} {W : Op Y} (h : Start v W)
local notation "L" => Tensor.left (Fock X) (Fock Z)
local notation "R" => Tensor.right (Fock X) (Fock Z)

def inject (W : Op Y) (C : Iso X Z) := L (m.inner W) * C

theorem outside {x : X} (hx : x ∉ Set.range j) :
    Commute (b x) (m.inner W) :=
  (m.exterior hx true W).1.mul_left (m.exterior hx false W).1

include h hj
theorem unit : (L (m.inner W))ᵀ * L (m.inner W) = 1 := by
  rw [left_t,← map_mul,m.inner_t,← m.inner_mul hj,h.orth,m.inner_one,map_one]

theorem preserve (hc : Passive S C) (hs : ∀ y, j y ∈ S) :
    Passive S (inject m W C) := by
  unfold inject
  refine ⟨?_,?_,?_⟩
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (L _)ᵀ,unit m hj h,Matrix.one_mul,hc.iso]
  · intro x hx s
    have hn : x ∉ Set.range j := by rintro ⟨y,rfl⟩; exact hx (hs y)
    obtain ⟨hu,hv⟩ := m.exterior hn s W
    exact ⟨next_pass (hu.map L) (hc.fixed _ hx s).1,next_pass (hv.map L) (hc.fixed _ hx s).2⟩
  intro x
  apply next_pass _ (hc.singles x)
  apply Commute.map _ L
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y,rfl⟩ := hx
    rw [← m.inner_mismatch,commute_iff_eq,← m.inner_mul hj,← m.inner_mul hj,h.odd,h.odd']
  have e (s : Bool) : Commute (num s x) (m.inner W) :=
    (m.exterior hx s W).2.mul_left (m.exterior hx s W).1
  rw [mismatch_expand false]
  exact ((e _).add_left (e _)).sub_left (((e _).mul_left (e _)).add_left
    ((e _).mul_left (e _)))

theorem fee_fixed (C : Iso X Z) (D : Op Z) :
    back (inject m W C) D = back C D := by
  change (L (m.inner W)*C)ᵀ * R D * (L (m.inner W)*C) = Cᵀ * R D * C
  rw [transpose_mul,Matrix.mul_assoc _ (R D),← Matrix.mul_assoc (R D),
    (Tensor.commute ..).symm.eq,Matrix.mul_assoc _ (R D),Matrix.mul_assoc Cᵀ,
    ← Matrix.mul_assoc (L _)ᵀ,unit m hj h,Matrix.one_mul,Matrix.mul_assoc]

theorem act (hc : Cleared j C) :
    inject m W C = C + L (m.inner ((v-ground Y)*(ground Y)ᵀ)) * C := by
  have he (i : Fock Y) :
      L (m.inner ((W-1)*pin i)) * C =
        if i = vac Y then L (m.inner ((v-ground Y)*(ground Y)ᵀ)) * C else 0 := by
    by_cases hi : i = vac Y
    · subst i
      rw [ite_eq_left rfl,vacuum_pin,← Matrix.mul_assoc,Matrix.sub_mul,h.makes,Matrix.one_mul]
    rw [ite_eq_right hi]
    rcases dichotomy hi with ⟨y,hy⟩|⟨y,hy⟩
    · have hw : W * pin i = pin i := by
        calc
          _ = W * (mismatch y*pin i) := by rw [hy]
          _ = _ := by rw [← Matrix.mul_assoc,h.odd',hy]
      rw [Matrix.sub_mul,hw,Matrix.one_mul,sub_self,map_zero,map_zero,Matrix.zero_mul]
    rw [m.inner_mul hj,map_mul,Matrix.mul_assoc,clear_pin m hj hc hy,Matrix.mul_zero]
  have e := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [← Matrix.sum_mul,← map_sum,← map_sum,← Finset.mul_sum,pins,Matrix.mul_one,
    map_sub,m.inner_one,map_sub,map_one,Matrix.sub_mul,Matrix.one_mul,
    sum_ite_eq',ite_eq_left (mem_univ _)] at e
  exact (sub_eq_iff_eq_add'.mp e)

theorem apply_op (hc : Cleared j C) {B : Op Y} (hb : L (m.inner B)*C = 0)
    (hg : B * ground Y = 0) :
    L (m.inner B) * inject m W C = L (m.inner ((B*v)*(ground Y)ᵀ)) * C := by
  rw [act m hj h hc,Matrix.mul_add,hb,zero_add,← Matrix.mul_assoc,← map_mul,
    ← m.inner_mul hj,← Matrix.mul_assoc,Matrix.mul_sub,hg,sub_zero]

theorem observe (hc : Cleared j C) {B : Op Y} (hb : L (m.inner B)*C = 0)
    (hg : B * ground Y = 0) :
    front (inject m W C) (m.inner (Bᵀ*B)) =
    bracket v (Bᵀ*B) • front C (m.inner (pin (vac Y))) := by
  let K := B*v*(ground Y)ᵀ
  have e : Kᵀ*K = bracket v (Bᵀ*B) • pin (vac Y) := by
    unfold K
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (B*v)ᵀ,
      mass_mat,mass_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,vacuum_pin]
  change (inject m W C)ᵀ * L (m.inner (Bᵀ*B)) * (inject m W C) =
    _ • (Cᵀ * L (m.inner (pin (vac Y))) * C)
  rw [m.inner_mul hj,← m.inner_t,map_mul,← left_t,← Matrix.mul_assoc,← transpose_mul,
    Matrix.mul_assoc,apply_op m hj h hc hb hg]
  change (L (m.inner K)*C)ᵀ * (L (m.inner K)*C) = _
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Cᵀ,left_t,m.inner_t,
    ← map_mul,← m.inner_mul hj,e,map_smul,map_smul,Matrix.mul_smul,Matrix.smul_mul]

end AH.Seed
