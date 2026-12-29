module

public import Pairing.CutMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The exact variational inequality for removal of an arbitrary block -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Block
open GibbsTrace Copy Walk Spectral

variable {X Y I : Type} [Fintype X] [Fintype Y] {f : Y → X}

def singles (f : Y → X) := ∑ y, mismatch (f y)
def number (f : Y → X) := ∑ y, siteN (f y)
theorem split_number (f : Y → X) : number f = singles f + (count f + count f) := by
  simp only [number,singles,count,siteN,site_decomposition,sum_add_distrib]

theorem range_sum {M : Type} [AddCommMonoid M] (hf : Function.Injective f) (g : X → M) :
    (∑ x, if x ∈ Set.range f then g x else 0) = ∑ y, g (f y) := by
  have he : univ.filter (fun x => x ∈ Set.range f) = univ.image f := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image,Set.mem_range]
  rw [← sum_filter,he,sum_image hf.injOn]

variable (m : Move f) (hf : Function.Injective f)
include hf in
theorem number_diff : N X - m.outer (N X) = number f := by
  rw [number,← range_sum hf siteN,N,map_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [map_add,m.outer_occupation hf,m.outer_occupation hf]
  split <;> simp [siteN]

include hf in
theorem double_diff : double X - m.outer (double X) = count f := by
  rw [count,← range_sum hf (fun x => pair x x),double,map_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [num_eq,m.outer_double hf]
  split <;> simp

variable [Fintype I] [AddCommGroup X] (δ : I → X) (w : Arc X I → ℝ)

def removed (f : Y → X) : Op X :=
  ∑ a, if dst δ a ∈ Set.range f ∨ src δ a ∈ Set.range f then w a • bond δ a else 0

include hf in
theorem walk_diff : walk δ w - m.outer (walk δ w) = removed δ w f := by
  rw [walk,map_sum,← sum_sub_distrib,removed]
  apply sum_congr rfl
  intro a _
  rw [bond,map_smul,map_add,m.outer_hop hf,m.outer_hop hf]
  split <;> simp

local notation "d" => Fintype.card I
variable (t U ν β : ℝ)
local notation "A" => electric δ t U (chem d t U ν) w
include hf in
theorem electric_diff : A - m.outer A =
    (U/2) • singles f - t • removed δ w f + ((4*d-ν)*scale t U/2) • number f := by
  have en := number_diff m hf
  have ed := double_diff m hf
  have ew := walk_diff m hf δ w
  rw [electric,map_sub,map_sub,map_smul,map_smul,map_smul,chem,
    show m.outer (N X) = N X - number f by rw [← en]; abel,
    show m.outer (double X) = double X - count f by rw [← ed]; abel,
    show m.outer (walk δ w) = walk δ w - removed δ w f by rw [← ew]; abel,split_number]
  module

variable [AddCommGroup Y] (ε : I → Y) (τ : ℝ)

omit [AddCommGroup X] in
theorem reference_map :
    m.inner (reference ε τ 1 τ) = τ • cost ε f + count f + τ • singles f := by
  simp only [reference,double,defects,one_smul,num_eq,map_add,map_smul,map_sum,m.inner_grad,
    m.inner_double,m.inner_mismatch,count,cost,singles]
  rw [sum_comm]

theorem reference_symm : (reference ε τ 1 τ).IsSymm := by
  rw [IsSymm,← reorder_twice (reference ε τ 1 τ),reorder_reference,← (reorder Y).transp,
    (ref_symm ε τ 1 τ).eq]

theorem reference_trace : Real.log (total (reference ε τ 1 τ) 1) = logZ ε τ 1 := by
  rw [logZ,total,total,thermal,thermal,← (reorder Y).trace, (reorder Y).exp,map_smul,
    reorder_reference]

include hf in
theorem remove_bound (ha : (A).IsSymm) :
    β*(U/2 * ev A β (singles f) - t * ev A β (removed δ w f) +
        (4*d-ν)*scale t U/2 * ev A β (number f)) ≤
    logZ ε τ 1 + (τ * ev A β (cost ε f) + ev A β (count f) + τ * ev A β (singles f)) := by
  obtain ⟨m⟩ := exists_move hf
  have h := Tensor.compare ha (reference_symm ε τ) β m.iso
  change β * ev A β (A - m.outer A) ≤ _ + ev A β (m.inner (reference ε τ 1 τ)) at h
  rw [reference_trace,reference_map,electric_diff m hf] at h
  simpa only [ev_add,ev_sub,ev_smul] using h

end AH.Block
