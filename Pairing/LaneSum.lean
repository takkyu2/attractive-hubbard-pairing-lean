module

public import Pairing.Lane
public import Pairing.PanelSize

/-! # Replacing a sum over pulses by a sum over the common active stages -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I σ : Type} [Fintype X] [Fintype I] [AddCommGroup X] [LinearOrder σ]
  {N : ℕ} {T : Record X N} {t U μ β : ℝ} {δ : I → X}
  {A : σ → Placed (Depth N (width X I)) X}

local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "P" => pieces Λ A
local notation "E" => Entry Λ A
local notation "ys" => y Λ A
local notation "xs" => x Λ A
local notation "wt" => w Λ A

local notation "𝕃" => lane δ t U μ β T A
variable {s d : σ} {p q : Bool} {a b : Strip X I N}
  {l : Index X I} {u : Fin N}
  (h : Tiled (finePins I T) (lines δ t U μ β T) A)
  (ha : A s = .quiet a p) (hb : A d = .quiet b q)
  (hd : Simple δ)

omit [Fintype X] [Fintype I] [LinearOrder σ] in
theorem label_unique {l m : Index X I} (hd : Simple δ)
    (h₁ : tail δ l = tail δ m) (h₂ : head δ l = head δ m) : l = m := by
  cases l with
  | inl a =>
    cases m with
    | inl b => exact congrArg Sum.inl (Strong.arc_unique hd h₂ h₁)
    | inr j => exact (Strong.arc_distinct hd a (h₂.trans h₁.symm)).elim
  | inr j =>
    cases m with
    | inl a => exact (Strong.arc_distinct hd a (h₂.symm.trans h₁)).elim
    | inr k => exact congrArg Sum.inr h₁

include h ha hb hd

theorem lane_unique (hy : a.site = tail δ l) (hx : b.site = head δ l)
    {i : E} (hi : i ∈ 𝕃 s d) : gate i = l := by
  obtain ⟨_,he,hf⟩ := lane_info h ha hb hi
  exact label_unique hd (he.symm.trans hy) (hf.symm.trans hx)

theorem lane_sum (hy : a.site = tail δ l) (hx : b.site = head δ l)
    (f : Stamp N (width X I) → ℝ → ℝ) (hz : ∀ v, f v 0 = 0) :
    ∑ i ∈ 𝕃 s d, f i.val (wt i) =
      ∑ v ∈ track T a ∩ track T b, f (gateSlot v l) (dt N * rate t (μ+U/2) β l) := by
  have hh (i : E) (hi : i ∈ 𝕃 s d) := lane_unique h ha hb hd hy hx hi
  by_cases he : dt N * rate t (μ+U/2) β l = 0
  · rw [he]
    simp only [hz,sum_const_zero]
    exact sum_eq_zero fun i hi => by rw [cost_eq,hh i hi,he,hz]
  have hs : (𝕃 s d).image stage = track T a ∩ track T b := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact (lane_info h ha hb hi).1
    intro hv
    obtain ⟨i,hi,hv'⟩ := lane_has h ha hb hy hx hv he
    exact mem_image.mpr ⟨i,hi,(gate_inj.mp ((stamp i).trans hv')).1⟩
  have hu : Set.InjOn stage (↑(𝕃 s d)) :=
    fun i hi j hj h' => identified i j h' ((hh i hi).trans (hh j hj).symm)
  rw [← hs,sum_image hu]
  refine sum_congr rfl fun i hi => ?_
  rw [cost_eq,← stamp i,hh i hi]

end AH.Sweep.Panel
