module

public import Pairing.VacantAverage
public import Pairing.MomentBand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the first inverse up to a specified shear -/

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

local notation "Γ" => spatial g i
local notation "Q₀" => Flux.Gauge.lift Γ Prod.snd Prod.snd (M₀)⁻¹
local notation "W₀" => envelope (length (m := m) g) b
local notation "W₁" => envelope (length (m := m) g) (b/2)
variable {A₉ : ℝ} {valid₀ : Label m X → Prop}
variable {x y : Label m X} {z : Coord m} {w : Point X I (side n)}
  {c d : Fin (side n)} {s s' : Stamp (side n) (width X I)} {p : X}
local notation "B" => spanTime X I
local notation "ℓ" => edgeMeasure (tail δ) t β k T
local notation "r₀" => edgeMeasure (head δ) t β k T
local notation "u₀" => (dt (side n)*(β*t))
local notation "𝒬" => (fun u : Point X I (side n) => ∑ w, r₀ x w * Q₀ w u)
local notation "a₀" => (β*t/(side m:ℝ))

variable {D : ℝ}
def accessCost (X : Type) [Fintype X] (a H D : ℝ) :=
  H*(4*D) + (7*a + 2*Fintype.card X*H)
local notation "K₀" => accessCost X a₀ A₉ D

variable (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
  (hd : Fintype.card I ≤ 3) (he : side n = side m*k) (hk : 0 < k)
  (hb : 8 ≤ b) (hD : 1 ≤ D) (ha : 1 ≤ β*t/(side m:ℝ))
  (hv : InverseBound g t U μ β b i k T A₉ valid₀) (hx : valid₀ x)
  (hy : Spaced k D y.1 T)

include ht hβ hμ hd he hk hb hD ha hv hx hy

theorem single_gate {j : Fin (side n)} (hj : j ∈ band n k z) (hf : T j = none)
    (r : Index X I) (p : X) :
    𝒬 (gateSlot j r,p) ≤ K₀ * 2^rad (z-y.1) := by
  have hb' : 2 ≤ b := by linarith
  obtain ⟨h₁,h₂⟩ := clearance_scale he hk hD ha y.1 z
  obtain ⟨c,d,hc,hd',hg,hj'⟩ := elbow he h₁ (hy z) hj hf
  obtain ⟨s,hs,hp⟩ := hv.average g ht hβ hb' hx hj' hg h₂ p
  have hm := hv.oscillation g ht hβ hμ hd he hk hb' hx hj'
    (contains_stamp hc hd' (band_gate _ r)) hs p
  refine hm.trans ((add_le_add hp le_rfl).trans ?_)
  rw [accessCost,add_mul,← mul_assoc]
  refine add_le_add le_rfl (le_mul_of_one_le_right ?_ (one_le_pow₀ (by norm_num)))
  have := hv.nonneg
  positivity

theorem gate_line (v : Point X I (side n)) :
    (∑ u, 𝒬 u * |Λ u v|) ≤
    K₀ * ∑ z : Label m X, 2^rad (z.1-y.1) * r₀ z v := by
  have hD' := zero_lt_one.trans_le hD
  have hp : 0 ≤ K₀ := by have := hv.nonneg; unfold accessCost; positivity
  have hn (z : Label m X) (_ : z ∈ univ) :
      0 ≤ (2:ℝ)^rad (z.1-y.1) * r₀ z v :=
    mul_nonneg (by positivity) ((edgeMeasure_contact ht hβ _ _).nn _)
  by_cases h : ∃ u, Λ u v ≠ 0
  · obtain ⟨u,hu⟩ := h
    have ht' := timed δ t U μ β T
    rw [sum_eq_single_of_mem u (mem_univ _) (by
      intro a _ ha
      rw [show Λ a v = 0 from Classical.by_contradiction fun h' =>
        ha (ht'.single _ _ _ _ h' hu
          ((ht'.localTime _ _ h').1.trans (ht'.localTime _ _ hu).1.symm)).1,abs_zero,mul_zero])]
    obtain ⟨j,hj,hq,hp',_⟩ := entry_exact hu
    obtain ⟨w,hw,he'⟩ := (serviced I T).mp hj
    let z : Label m X := (bandOf m k u.1,head δ j)
    have hs : w ∈ band n k z.1 := by
      unfold z; rw [← he']; exact band_in he hk _ _
    have hv' : r₀ z v = u₀ := by
      unfold edgeMeasure
      exact ite_eq_left ⟨j,w,hs,hw,by rw [he']; exact hp',rfl⟩
    have hu' : 𝒬 u ≤ K₀ * 2^rad (z.1-y.1) := by
      have hh := single_gate g ht hβ hμ hd he hk hb hD ha hv hx hy hs hw j u.2
      rw [he',Prod.mk.eta] at hh
      exact hh
    refine (mul_le_mul hu' (entry_bound ht hβ hμ u v)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((congrArg ((2:ℝ)^rad (z.1-y.1) * ·) hv'.symm).le.trans
      (single_le_sum hn (mem_univ z))) hp
  push Not at h
  simp only [h,abs_zero,mul_zero,sum_const_zero]
  exact mul_nonneg hp (sum_nonneg hn)

end AH.Sweep.Beacon
