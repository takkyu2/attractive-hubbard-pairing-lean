module

public import Pairing.PinEdit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passage from raw time buffers to active time buffers -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel
open Records Wick.Clock Wick.Clock.ArrayCore

variable {X I : Type} {N : ℕ} {T T' : Record X N}

open Census Census.Group
variable [Fintype X] [Fintype I] [AddCommGroup X] {L h : ℕ} {y η β U : ℝ}

omit [Fintype X] [AddCommGroup X] in
theorem loss_count (hg : GapScales (dt N*(β*U/2)) y L h)
    (ht : lost T*(β*U/2) ≤ η/y) (he : η ≤ 1) :
    (occupiedSteps T).card ≤ L := by
  have hy := hg.wide
  have hh : η/y ≤ 1 := (div_le_one (by positivity)).mpr (he.trans hy)
  have ha : ((occupiedSteps T).card:ℝ) ≤ L := by
    apply le_of_mul_le_mul_left _ hg.pos
    unfold lost at ht
    linarith only [hy,hh,hg.lo,ht]
  exact_mod_cast ha

variable (I) (T)

theorem age_mono {u v : Node X I N} (h : u.1 ≤ v.1) : age I T u ≤ age I T v :=
  card_le_card fun _ hu =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1,(mem_filter.mp hu).2.2.trans_le h⟩

theorem age_stamp (i : Fin N) (x : X) :
    age I T (pinSlot X I i,x) ≤ i.val ∧
      i.val ≤ age I T (pinSlot X I i,x) + (occupiedSteps T).card := by
  let A := ageSet I T (pinSlot X I i)
  have ha (k : Fin N) : k ∈ A ↔ T k = none ∧ k < i := by
    have hn : ¬ ((order X I).symm (.inr 0)).castSucc < (start X I).castSucc := by
      change ¬ _ < (0:ℕ)
      omega
    simp [A,ageSet,gateSlot,pinSlot,stamp_lt,hn]
  have hu : A ⊆ Iio i := fun k hk => mem_Iio.mpr ((ha _).mp hk).2
  have hl : Iio i ⊆ A ∪ occupiedSteps T := by
    intro k hk
    by_cases he : T k = none
    · exact mem_union_left _ ((ha _).mpr ⟨he,mem_Iio.mp hk⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  have h₁ := card_le_card hu
  have h₂ := (card_le_card hl).trans (card_union_le _ _)
  rw [Fin.card_Iio] at h₁ h₂
  exact ⟨h₁,h₂⟩

def reserve (L k : ℕ) := (k+2)*(8*L+1)+L

variable {I T} {v z : Node X I N} {a b p q : Fin N} {k : ℕ} {f : X → ℕ}

theorem buffered_time (ht : (occupiedSteps T).card ≤ L)
    (hl : p.val + reserve L k ≤ a.val) (hr : b.val + reserve L k ≤ q.val)
    (ha : pinSlot X I a ≤ z.1) (hb : z.1 ≤ pinSlot X I b)
    (he : radius I T L f z v ≤ k+1) :
    pinSlot X I p < v.1 ∧ v.1 < pinSlot X I q := by
  have h₀ := (max_le_iff.mp he).2
  have hd : elapsed (age I T v) (age I T z) < (k+2)*(8*L+1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_of_le h₀)
  have hp := age_stamp I T p v.2
  have hq := age_stamp I T q v.2
  have h₁ := age_stamp I T a v.2
  have h₂ := age_stamp I T b v.2
  have h₃ := age_mono I T (u := (pinSlot X I a,v.2)) (v := z) ha
  have h₄ := age_mono I T (u := z) (v := (pinSlot X I b,v.2)) hb
  unfold reserve at hl hr
  unfold elapsed at hd
  constructor
  · by_contra! hh
    have := age_mono I T (u := v) (v := (pinSlot X I p,v.2)) hh
    omega
  by_contra! hh
  have := age_mono I T (u := (pinSlot X I q,v.2)) (v := v) hh
  omega

end AH.Sweep.Panel
