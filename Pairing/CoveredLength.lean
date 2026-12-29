module

public import Pairing.Breadth
public import Pairing.Cloud
public import Pairing.TorusPacking
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint tail for obstacles that can affect any specified set of spacetime labels -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Filter Topology

variable {n m l k : ℕ}

variable {X I : Type} [AddCommGroup X] [Fintype I] {δ : I → X} (g : Grid δ (side l))


variable [Fintype X] {t U μ β b : ℝ} (i : I)
local notation "Z₀" => Z δ t U μ β

theorem length_cost (hs : Simple δ) (hd : Fintype.card I ≤ 3)
    (ht : 0 < t) (hU : 0 < U) (hμ : |μ+U/2| ≤ t) (hβ : 0 < β) (hb : 1024 ≤ b)
    (hc : 512*Fintype.card I*t*b^16 ≤ U) (ha : 128*(side m:ℝ)*Real.log b ≤ β*U) :
    ∀ᶠ N in atTop, ∀ (n k j : ℕ), N = side n → side n = j+j → side n = side m*k → 0 < k →
      ∀ (T : Finset (Label m X)) (r : ℕ) (E : Finset (Record X (side n))),
      (∀ R ∈ E, r ≤ ∑ p ∈ markers g t U μ β b i m k R, breadth (length g) T p) →
      (∑ R ∈ E, probMass δ t U μ β i R) ≤
        3 * Z₀ * Real.exp (T.card * (65536/b^5)) / b^r := by
  have hz := Z_pos δ t U μ β
  have hb' : 1 ≤ b := by linarith
  filter_upwards [torus_packing g i hs hd ht hU hμ hβ hb hc ha]
    with N h n k j hn hj he hk T r E hE
  have hC : Cloud (markers (n := n) g t U μ β b i m k) (probMass δ t U μ β i)
      (3*Z₀) (fun p => toll b (span (length g) p)) :=
    ⟨fun _ => prob_nn ..,fun _ => by unfold toll; positivity,fun P => by
      refine le_trans (le_of_eq ?_) (h n k j hn hj he hk P)
      refine sum_congr ?_ (fun _ _ => rfl)
      ext R
      simp only [mem_filter]⟩
  exact (hC.tail hb' (breadth (length g) T) E r hE).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (breadth_sum hb (length_sum g hd) T))
      (by positivity)) (by positivity))

omit [Fintype X] in
theorem one_bad {v : Label m X} {C : Finset (Bond m X)} (hv : hidden g C v) :
    1 ≤ ∑ p ∈ C, breadth (length g) {v} p := by
  obtain ⟨p,hp,hv'⟩ := hv
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hp)
  have ht : hits (length g) {v} p := ⟨v,mem_singleton_self _,hv'⟩
  rw [breadth,ite_eq_left ht]
  exact Nat.succ_pos _

end AH.Sweep.Beacon
