module

public import Pairing.BandLines
public import Pairing.BackArc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A cutoff with arbitrary shape on the coarse grid costs at most two time links per label -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {T : Record X (side n)} {u v : Point X I (side n)}
  {t U μ β b : ℝ} {i : I} (g : Grid δ (side l))
local notation "M₀" => spacetime δ t U μ β i T
local notation "Λ" => lines δ t U μ β T

variable {z : Label m X} (he : side n = side m * k) (hk : 0 < k)
local notation "D₀" => Depth (side n) (width X I)
local notation "ℬ" => Clock.backbone (finePins I T)
local notation "π₀" => (labelAt (n := n) (X := X) (I := I) m k)

variable {S : Finset (Label m X)}
def fence (S : Finset (Label m X)) (k : ℕ) (u : Point X I (side n)) :=
  if labelAt m k u ∈ S then (0:ℝ) else 1

local notation "χ" => (fence (n := n) (I := I) S k)
local notation "W₀" => wall ℬ ℬ χ

omit [AddCommGroup X] in
theorem fence_small (u v : Point X I (side n)) : |χ u - χ v| ≤ 1 := by
  unfold fence
  split_ifs <;> norm_num

omit [AddCommGroup X] in
theorem fence_binary (u : Point X I (side n)) : χ u = 0 ∨ χ u = 1 := by
  unfold fence; split <;> simp

theorem fence_diff (h : W₀ u v ≠ 0) :
    bandOf m k u.1 ≠ bandOf m k v.1 ∧ ℬ u v ≠ 0 := by
  rw [wall,Matrix.of_apply,mul_comm _ (χ v),← sub_mul] at h
  obtain ⟨ht,hv⟩ := mul_ne_zero_iff.mp h
  have hx : u.2 = v.2 := of_not_not fun h' => hv (Clock.by_site h')
  exact ⟨fun h' => sub_ne_zero.mp ht (by unfold fence; rw [show π₀ u = π₀ v from Prod.ext h' hx]),hv⟩

theorem fence_weight (u v : Point X I (side n)) :
    |sliceAt m k z W₀ u v| ≤ 1 := by
  by_cases h : sliceAt m k z W₀ u v = 0
  · rw [h,abs_zero]; exact zero_le_one
  obtain ⟨hz,hw⟩ := sliceAt_ne h
  obtain ⟨hd,hb⟩ := fence_diff hw
  have hl := (off_time hb (fun he => hd (congrArg _ he))).2.2
  rw [sliceAt,Matrix.of_apply,ite_eq_left hz,wall,Matrix.of_apply,mul_comm _ (χ v),← sub_mul,
    abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (fence_small ..)).trans hl

include he hk

theorem fence_card (z : Label m X) : (edges (sliceAt m k z W₀)).card ≤ 2 := by
  let E := edges (sliceAt m k z W₀)
  let f := fun x : Point X I (side n) × Point X I (side n) => x.1.1.val
  let s : Finset ℕ := {D₀,(z.1.val+1)*k*(width X I+1)}
  have hh (x) (hx : x ∈ E) : x.1.2 = z.2 ∧ x.1.2 = x.2.2 ∧
      (x.1.1.val + 1 = x.2.1.val ∨ x.1.1 = Fin.last D₀ ∧ x.2.1 = 0) ∧ f x ∈ s := by
    obtain ⟨hz,hw⟩ := sliceAt_ne (u := x.1) (v := x.2) (mem_filter.mp hx).2
    obtain ⟨hd,hb⟩ := fence_diff hw
    obtain ⟨hx',hh',_⟩ := off_time hb (fun he => hd (congrArg _ he))
    refine ⟨congrArg Prod.snd hz,hx',hh',?_⟩
    rcases hh' with h|⟨h,_⟩
    · have hv : bandOf m k x.1.1 = z.1 := congrArg Prod.fst hz
      have hy := at_boundary he hk h hd
      rw [hv] at hy
      exact mem_insert_of_mem (mem_singleton.mpr hy)
    exact mem_insert.mpr (.inl (by simp [f,h]))
  have hi : Set.InjOn f E := by
    intro x hx y hy hxy
    have he' : x.1.1 = y.1.1 := Fin.ext hxy
    obtain ⟨h₁,h₂,h₃,_⟩ := hh _ hx
    obtain ⟨h₄,h₅,h₆,_⟩ := hh _ hy
    refine Prod.ext (Prod.ext he' (h₁.trans h₄.symm))
      (Prod.ext (Fin.ext ?_) (h₂.symm.trans (h₁.trans (h₄.symm.trans h₅))))
    rw [he'] at h₃
    rcases h₃ with h₃|⟨h₃,h₇⟩ <;> rcases h₆ with h₆|⟨h₆,h₈⟩ <;>
      simp only [Fin.ext_iff,Fin.val_last,Fin.val_zero] at * <;> omega
  exact (card_le_card_of_injOn f (t := s) (fun x hx => (hh _ hx).2.2.2) hi).trans
    ((card_insert_le ..).trans (by simp))

theorem fence_bill (z : Label m X) : rowBill W₀ π₀ z ≤ 2 := by
  rw [row_volume]
  exact (volume_bound _ zero_le_one fence_weight (fence_card he hk z)).trans_eq (by simp)

end AH.Sweep.Beacon
