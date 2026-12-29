module

public import Pairing.MeterStable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Read distance in cells pays the resolution required by the threshold law -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}

variable {Y : ℝ}

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "W₀" => envelope d b
local notation "th" => (h = head δ ∨ h = tail δ)

variable (G : Gallery δ t β b Y k d T A A' u v u' v' χ S)
include G

omit G [Fintype X] [Fintype I] [AddCommGroup X] in
theorem rank_gain {j M : ℕ} (hb : 1 ≤ b) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hh : 1/b ≤ q^(M+4)) (hj : 4 ≤ j) : 1/b^(j/2)/4 ≤ q^(j+M+1) := by
  have h₁ : j+M+1 ≤ (M+4)*(j/2) := by
    have ht := Nat.mul_le_mul_left M (show 2 ≤ j/2 by omega)
    rw [Nat.add_mul]
    omega
  apply le_trans _ (pow_le_pow_of_le_one hq hu h₁)
  rw [pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hh _)
  rw [_root_.one_div_pow]
  exact div_le_self (by positivity) (by norm_num)

omit G [Fintype X] [Fintype I] [AddCommGroup X] in
theorem rank_distance {j K D r s i : ℕ} (hk : 2*D+8 ≤ K)
    (hj : K*(r+1) < j) (he : j ≤ s+D) (hi : i ≤ r) :
    j/2 + 3*i < s := by
  have ht := Nat.mul_le_mul_right (r+1) hk
  rw [Nat.add_mul,Nat.mul_add (2*D),Nat.mul_one,Nat.mul_add 8] at ht
  omega

def zoneOf (m k : ℕ) (S : Finset (Label m X)) (u v : ι → Point X I (side n)) :=
  S ∪ (univ.image fun i => labelAt m k (u i)) ∪ (univ.image fun i => labelAt m k (v i))

theorem Gallery.rank_change {j K D R M : ℕ} (ht : sameClock T T') (x y : Label m X)
    (hw : ∀ y, ∑ z, W₀ z y ≤ 768)
    (hh : ∀ z ∈ zoneOf m k S u v, j ≤ d x z + D) (hk : 2*D+8 ≤ K)
    (hd : d x y ≤ R) (hq : 0 ≤ q) (hu : q ≤ 1) (hs : 1/b ≤ q^(M+4)) :
    |levelAt δ t β b Y k d T A (x,y) - levelAt δ t β b Y k d T' A' (x,y)| ≤ 1/2 ∧
      (K*(R+1) < j →
        |levelAt δ t β b Y k d T A (x,y) - levelAt δ t β b Y k d T' A' (x,y)| ≤
          q^(j+M+1)) := by
  refine ⟨(G.near_level ht _).trans (by norm_num),fun hj => ?_⟩
  have h₁ (z) (hz : z ∈ zoneOf m k S u v) := rank_distance hk hj (hh z hz) hd
  have h₂ := Nat.le_mul_of_pos_right K (by omega : 0 < R+1)
  apply le_trans _ (rank_gain (j := j) (b := b) (by linarith only [G.hb]) hq hu hs (by omega))
  apply G.far_level ht x y hw
  · exact fun i => h₁ _ (mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
  · exact fun i => h₁ _ (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))))
  exact fun z hz => h₁ z (mem_union.mpr (.inl (mem_union.mpr (.inl hz))))

end AH.Sweep.Beacon
