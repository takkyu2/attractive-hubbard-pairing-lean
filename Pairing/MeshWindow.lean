module

public import Pairing.ClockTune
public import Pairing.MeshScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Receiving bins specified solely in exchange units -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group
open Records

variable {B : Type} [Fintype B] {K M L h n : ℕ} {S : Finset (Coord n)}
  {A : B → Bin n} {E D η r x y τ t U β : ℝ}

def normalized (n : ℕ) (x y τ : ℝ) := (dt (side n)*τ)*y^200 = 4*x

theorem physical_scale (n : ℕ) (ht : 0 < t) (hU : 0 < U) (β : ℝ) :
    normalized n (dt (side n)*(β*U/2)) (dilate t U) (β*scale t U) := by
  unfold normalized
  rw [show (200:ℕ) = 100*2 by rfl,pow_mul,dilate_spec ht hU,scale]
  field_simp
  ring

theorem normalized.measure (hn : normalized n x y τ) (S : Finset (Coord n)) :
    duration S τ * y^200 = 4*x*S.card := by
  unfold duration
  rw [show (S.card:ℝ)*dt (side n)*τ*y^200 =
    (dt (side n)*τ*y^200)*S.card by ring,hn]

theorem clock_blocks (hd : Layout S A) (hs : duration S τ ≤ E)
    (hn : normalized n x y τ) (hg : GapScales x y L h) :
    (allBlocks A L).card * Real.exp (-(x*L/2)) ≤ E*y^200*Real.exp (-y) := by
  have hl : 1 ≤ x*L := by linarith [hg.lo,hg.wide]
  have hp := hg.pos
  have hh : ((allBlocks A L).card:ℝ) * L ≤ S.card := by exact_mod_cast hd.block_count L
  have hu := mul_le_mul_of_nonneg_right hs (show 0 ≤ y^200 by positivity)
  rw [hn.measure] at hu
  have hh' : ((allBlocks A L).card:ℝ) ≤ E*y^200 := by
    linarith only [hu,mul_le_mul_of_nonneg_left hh hp.le,
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (allBlocks A L).card),
      (Nat.cast_nonneg (allBlocks A L).card : (0:ℝ) ≤ _)]
  exact mul_le_mul hh' (Real.exp_le_exp.mpr (by linarith [hg.lo]))
    (Real.exp_pos _).le ((Nat.cast_nonneg _).trans hh')

theorem clock_guards (hr : 4 ≤ r) (hb : (Fintype.card B:ℝ) ≤ r)
    (hn : normalized n x y τ) (hg : GapScales x y L h) (hy : 60*r^3 ≤ y^199)
    (S : Finset (Coord n)) (A : B → Bin n) :
    r^2*duration (S ∩ allGuards A L) τ ≤ 1 := by
  have hp := hg.pos
  have hr₀ : 0 < r := by linarith
  have hy₀ := zero_lt_one.trans_le hg.wide
  have h₁ : ((S ∩ allGuards A L).card:ℝ) ≤ Fintype.card B * (5*(L:ℝ)) := by
    exact_mod_cast (card_le_card inter_subset_right).trans (guards_card A L)
  apply le_of_mul_le_mul_right _ (pow_pos hy₀ 200)
  rw [mul_assoc,hn.measure,one_mul]
  calc
    _ ≤ r^2*(4*x*(r*(5*L))) := by
      have hh := h₁.trans (mul_le_mul_of_nonneg_right hb (by positivity))
      gcongr
    _ = 20*r^3*(x*L) := by ring
    _ ≤ 20*r^3*(3*y) := mul_le_mul_of_nonneg_left hg.hi (by positivity)
    _ = 60*r^3*y := by ring
    _ ≤ y^199*y := mul_le_mul_of_nonneg_right hy hy₀.le
    _ = _ := (pow_succ y 199).symm

theorem clock_mesh (ht : Tuning M K E D η r y) (hd : Layout S A) (hs : duration S τ ≤ E)
    (hb : (Fintype.card B:ℝ) ≤ r) (hn : normalized n x y τ) (hg : GapScales x y L h)
    (hk : r ≤ 2^K) (hx : x*M ≤ η) (hη : η ≤ 1)
    (hl : ∀ b, D ≤ duration (A b).indices τ) :
    Mesh A S M K L h x η (lowerTime D y) r := by
  refine ⟨hd,hg.fits,hk,hx,hη,ht.margin,?_,ht.bound (clock_blocks hd hs hn hg) hg.cap hb⟩
  intro b
  have he := mul_le_mul_of_nonneg_right (hl b) (show 0 ≤ y^200 by positivity)
  rw [hn.measure,Bin.size] at he
  unfold lowerTime
  linarith only [he]

end AH.Census.Group
