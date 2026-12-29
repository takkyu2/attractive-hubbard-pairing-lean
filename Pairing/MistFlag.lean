module

public import Pairing.MistWindow
public import Pairing.MistRadius
public import Pairing.MistExchange
import Mathlib.Tactic.Linarith

/-! # Producing the multiscale flags directly from the disjoint dyadic ball law -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Risk
open QXY QXY.Ray QXY.Dipole

variable {n j i : ℕ} {x y z : Site n} {a b : Request n} {Q R C : List (Request n)}
  {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Site n)}

variable {β δ m r s t k : ℕ} {E E' : Ω → Request n → Prop} {o : Ω}
  {V : Ω → ℝ} {c : ℝ} {S T : Request n → Prop}

def watch (X : Ω → Finset (Site n)) (E : Ω → Request n → Prop) (k : ℕ) : MapData n Ω where
  sites := X
  clear o a := ¬window E a.2 (rim a.1) (grade a.1+1) k o
  alarm o a := window E a.2 (rim a.1) a.1 (grade a.1+1) o

theorem child_clear (hi : lag j ≤ i) (hi' : i ≤ j) (hy : dist x y ≤ horizon j)
    (he : (watch X E k).clear o (j+1,x)) (ha : ¬(watch X E k).alarm o (j+1,x)) :
    (watch X E k).clear o (i,y) := by
  rintro ⟨l,hl,z,hz,hh⟩
  have hx := mem_disk.mpr ((dist_tri x y z).trans
    ((Nat.add_le_add hy (mem_disk.mp hz)).trans (into_rim hi')))
  obtain ⟨hl,hk⟩ := mem_Ico.mp hl
  by_cases ht : l ≤ grade (j+1)
  · exact ha ⟨l,mem_Ico.mpr ⟨by unfold lag at hi; unfold grade at hl; omega,Nat.lt_succ_iff.mpr ht⟩,z,hx,hh⟩
  exact he ⟨l,mem_Ico.mpr ⟨Nat.lt_of_not_ge ht,hk⟩,z,hx,hh⟩

theorem watch_alarm (hj : Joint μ E 1000) (X : Ω → Finset (Site n)) (k : ℕ)
    (hq : Q.Pairwise apart) :
    μ (fun o => marks (watch X E k) o Q) ≤ priceOf fine Q := by
  refine transfer (E' := (watch X E k).alarm) (ρ := reach) hj fine_pos ?_ hq
  intro a V c hb
  exact (hb.window_le (by decide) (fun _ hi _ hy =>
    rim_fits (Nat.le_of_lt_succ (mem_Ico.mp hi).2) hy)).trans
      (mul_le_mul_of_nonneg_right (rim_cost a.1 a.2) hb.pos)

theorem watch_dirty (hj : Joint μ E 1000) (X : Ω → Finset (Site n)) (k j : ℕ) (x : Site n) :
    μ (fun o => bit (¬(watch X E k).clear o (j,x))) ≤ baseFee j := by
  have ha := (hj.bound (fun _ => True)).window_le (i := j) (k := k)
    (x := x) (r := rim j) (by decide) (by simp)
  simp only [mul_one] at ha
  refine le_trans ?_ (ha.trans ((rim_cost j x).trans (fine_le j)))
  apply μ.mono
  intro o
  apply bit_mono
  intro hn
  obtain ⟨i,hi,y,hy,he⟩ := of_not_not hn
  exact ⟨i,mem_Ico.mpr ⟨le_trans (by unfold grade; omega : j ≤ grade j+1) (mem_Ico.mp hi).1,
    (mem_Ico.mp hi).2⟩,y,hy,he⟩

theorem watch_scheme (hc : Cover X E k) (hj : Joint μ E 1000) : Scheme μ (watch X E k) := by
  refine ⟨?_,fun o j x => child_clear (lag_le j) le_rfl (by simp),?_,
    fun _ hq => watch_alarm hj X k hq,watch_dirty hj X k⟩
  · intro o x he hx
    obtain ⟨i,hi⟩ := hc.covers o x hx
    by_cases ht : i ≤ grade 0
    · exact ⟨i,mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_iff.mpr ht⟩,x,by simp,hi⟩
    exact False.elim (he ⟨i,mem_Ico.mpr ⟨Nat.lt_of_not_ge ht,hc.bound _ _ hi⟩,x,by simp,hi⟩)
  intro o j x y hy he ha
  exact ⟨child_clear le_rfl (lag_le j) (by simp) he ha,
    child_clear le_rfl (lag_le j) (mem_disk.mp (mem_filter.mp hy).1) he ha⟩

theorem Thin.gain {P : Stream n} {B : ℝ} (h : Thin μ 1000 X) (T : Trial P B) :
    1/2 ≤ μ (fun o => prize T (X o)) := by
  obtain ⟨E,k,hc,hj⟩ := h
  exact (watch_scheme hc hj).gain T

end AH.Risk
