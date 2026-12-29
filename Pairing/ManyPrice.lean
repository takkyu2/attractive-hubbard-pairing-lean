module

public import Pairing.ManyWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Count a fixed toll once per insertion time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Wire.Many
open Records

variable {n m : ℕ} {X I W : Type} [Fintype X] [Fintype I] [Fintype W] [AddCommGroup X]
  {r : Rays n X W} {δ : I → X} {t U μ β u a z : ℝ} {F : Finset (Edge n X I W)}
  {ω : History n X I} (M : Finset (Coord n)) (hw : F ⊆ sel ω)

def bill (F : Finset (Edge n X I W)) (a b : ℝ) (k : Coord n) :=
  verticalPrice a (marked F k) * (if forced F k then 4*b else 1) * (if k ∈ M then 4 else 1)

omit [Fintype W] [Fintype I] [AddCommGroup X] in
theorem bill_nn (F : Finset (Edge n X I W)) (a b : ℝ) (hb : 0 ≤ b) (k : Coord n) :
    0 ≤ bill M F a b k := by
  unfold bill verticalPrice
  split_ifs <;> positivity

include hw
omit [AddCommGroup X] in
theorem bill_prod (a b : ℝ) : ∏ k, bill M F a b k = 4^M.card * ∏ i ∈ F, cost a b i := by
  have hp : ∏ i ∈ F, cost a b i = ∏ i, if i ∈ F then cost a b i else 1 := by
    rw [prod_ite_mem,univ_inter]
  rw [hp,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [bill,prod_mul_distrib,prod_ite_mem,univ_inter,prod_const,
    Fintype.prod_prod_type,cost,ite_self]
  have hs := space_prod b hw
  simp only [Fintype.prod_prod_type] at hs
  simp_rw [time_prod,hs]
  ring

variable {M} {A : Coord n → Op X} (ha : ∀ k ∈ M, UnitCross (A k))
  (hr : Flow r M δ ω.2 ω.1) (hc : tips (net r δ) F = ∅)
  (hs : Simple δ) (hv : ∀ P : Sites X, 1/2 ≤ verticalPrice a P)
  (hz : Fintype.card (Fock X) * (1/2:ℝ)^(m+m) ≤ z)
  (hf : 0 ≤ factor0 X U β u) (hl : factor0 X U β u ≤ 1) (hn : 0 ≤ u*(β*U/2))
  (ht : 0 < u*β*t) (hp : ∀ (P : Sites X) (s : Bool),
    Priced m z (verticalPrice a P) (protectedStep δ t U μ β P s u))
include ha hr hc hs hv hz hf hl hn ht hp

theorem pay (k : Coord n) :
    Costs m z (bill M F a (u*β*t) k) (fragment M A δ t U μ β u F k) := by
  have hm := hv (marked F k)
  by_cases hu : forced F k
  · obtain ⟨x,j,hx⟩ := hu
    have hei : k ∉ M := by
      intro h
      have he := (sel_side ω k x j (W := W)).mp (hw hx)
      rw [hr.quiet _ h] at he
      contradiction
    rw [bill,ite_eq_left (show forced F k from ⟨x,j,hx⟩),ite_eq_right hei,mul_one,
      forced_fragment hw k x j hx]
    apply cost_atom _ _ (unit_jump δ x j) (mul_nonneg hf ht.le) _ _ hz
      (by unfold verticalPrice; positivity)
    · nlinarith only [mul_le_mul_of_nonneg_right hl ht.le,mul_le_mul_of_nonneg_right hm ht.le]
    · simp only [separate,ite_eq_right hei,dust,gate,smul_smul]
    · intro i; simp [separate,hei,dust]
  rw [unforced_fragment k hu,bill,ite_eq_right hu,mul_one]
  by_cases hei : k ∈ M
  · rw [ite_eq_left hei]
    apply cost_atom _ _ (ha _ hei) zero_le_one _ _ hz (by unfold verticalPrice; positivity)
      (by linarith only [hm])
    · simp [collect,place,hei]
    · intro i; simp [collect,place,hei]
  rw [ite_eq_right hei,mul_one,marks_eq (k := k) (traffic hr hs) hw hc
    (fun i e => hei (e.symm ▸ hr.set.first i)) (fun i e => hei (e.symm ▸ hr.set.last i)) hu]
  simp only [collect,place,ite_eq_right hei]
  exact ⟨_,_,ordinary_cover _ _ _ _ _ _ _ hf hn,hp _ _,hp _ _⟩

theorem closed (he : side n = m+m) (hm : 0 < m) :
    ∑ R : Tape n X, |partialSum (sel (W := W)) (contribution M A δ t U μ β u R) F| ≤
      4^M.card*z * ∏ i ∈ F, cost a (u*β*t) i := by
  simp_rw [fragment_sum]
  choose p q kh using (fun k => pay hw ha hr hc hs hv hz hf hl hn ht hp k)
  have hu := envelope_cycle (p := p) (q := q) he hm (bill_nn M F a _ ht.le)
    (fun i => (kh i).1) (fun i => (kh i).2.1) (fun i => (kh i).2.2)
  rw [bill_prod M hw a _] at hu
  exact hu.trans_eq (by ring)

end AH.Wire.Many
