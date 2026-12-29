module

public import Pairing.Prepay
public import Pairing.MarkedWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute record sum for a sealed partial assignment -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Records
open Wire

variable {n m : ℕ} {X I W : Type} [Fintype X]

def UnitCross (A : Op X) := ∃ P Q, Cover A P Q ∧ Bound P 1 ∧ Bound Q 1

theorem unit_atom {A B : Single X} (h : Bound A 1) (k : Bound B 1) :
    UnitCross (A ⊗ₖ B) := ⟨_,_,.atom _ _,h.tensor h,k.tensor k⟩

theorem unit_jump [AddCommGroup X] (δ : I → X) (x : X) (j : Move I) :
    UnitCross (Wire.jump δ x j) := by
  rw [Wire.jump]
  split
  · rw [hop_down]
    exact unit_atom (unit_bound _) (transfer_bound ..)
  rw [hop_up]
  exact unit_atom (transfer_bound ..) (unit_bound _)

def Costs (m : ℕ) (z p : ℝ) (S : Mark X → Op X) :=
  ∃ P Q, Envelope S P Q ∧ Priced m z p P ∧ Priced m z p Q

variable {A B : Op X} {p w z : ℝ}

theorem cost_atom {S : Mark X → Op X} (M N : Sites X) (h : UnitCross A)
    (hw : 0 ≤ w) (hk : S none = w • A) (hs : ∀ i, S (some i) = 0)
    (hz : Fintype.card (Fock X) * (1/2:ℝ)^(m+m) ≤ z) (hp : 0 < p) (he : w ≤ p*(1/2)) :
    Costs m z p (fun a => mask M * S a * mask N) := by
  obtain ⟨P,Q,h,hp',hq'⟩ := h
  have he' (s : Bool) (D : Op X) (hd : Bound D 1) :
      Priced m z p (guard M s * (w • D) * guard N s) := by
    apply priced_small hp hz
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact ((((guard_bound M s).unit_mul hd).unit_mul (guard_bound N s)).smul hw).mono
      (by rwa [mul_one])
  have hc : Cover (S none) (w • P) (w • Q) := by rw [hk]; exact .smul hw h
  exact ⟨_,_,(envelope_one hs hc).surround (cover_mask M) (cover_mask N),
    he' false _ hp',he' true _ hq'⟩

variable [Fintype I] [Fintype W] [AddCommGroup X]
  {r : Wire.Pins n X W} {δ : I → X} {t U μ β u a : ℝ} {F : Finset (Edge n X I W)}
  {ω : History n X I} (hw : F ⊆ sel ω)

omit [Fintype W] in
theorem unforced_fragment (k : Coord n) (hu : ¬ forced F k) :
    fragment r A B δ t U μ β u F k = fun i =>
      mask (marked F (k-1)) * collect r A B δ t U μ β u k i * mask (marked F k) := by
  have he (l : Label X I) : allowed F k l := fun x j hj => False.elim (hu ⟨x,j,hj⟩)
  funext i
  simp only [fragment,ite_eq_left (he _),separate_sum]

include hw
theorem forced_fragment (k : Coord n) (x : X) (j : Move I) (hx : sideway (k,x) j ∈ F) :
    fragment r A B δ t U μ β u F k = fun i =>
      mask (marked F (k-1)) * separate r A B δ t U μ β u k i (some (x,j)) *
      mask (marked F k) := by
  have he : allowed F k (some (x,j)) := by
    intro y l hy
    rw [unique_move hw k x j hx hy]
  funext i
  rw [fragment,sum_eq_single_of_mem (some (x,j)) (mem_univ _),ite_eq_left he]
  intro l _ hl
  exact ite_eq_right fun hu => hl (hu _ _ hx)

variable (ha : UnitCross A) (hb : UnitCross B) (hr : Rule r δ ω.2 ω.1) (hc : tips (net r.rays δ) F = ∅)
  (hs : Simple δ) (hv : ∀ M : Sites X, 1/2 ≤ verticalPrice a M)
  (hz : Fintype.card (Fock X) * (1/2:ℝ)^(m+m) ≤ z)
  (hf : 0 ≤ factor0 X U β u) (hl : factor0 X U β u ≤ 1) (hn : 0 ≤ u*(β*U/2))
  (ht : 0 < u*β*t) (hp : ∀ (M : Sites X) (s : Bool),
    Priced m z (verticalPrice a M) (protectedStep δ t U μ β M s u))
include ha hb hr hc hs hv hz hf hl hn ht hp
theorem tape_price (k : Coord n) :
    Costs m z (toll r F a (u*β*t) k) (fragment r A B δ t U μ β u F k) := by
  have hm := hv (marked F k)
  by_cases hu : forced F k
  · obtain ⟨hei,hej⟩ := forced_times hw k hu hr
    rw [toll,ite_eq_left hu,ite_eq_right hei,ite_eq_right hej,mul_one,mul_one]
    obtain ⟨x,j,hx⟩ := hu
    rw [forced_fragment hw k x j hx]
    apply cost_atom _ _ (unit_jump δ x j) (mul_nonneg hf ht.le) _ _ hz
      (by unfold verticalPrice; positivity)
    · nlinarith only [mul_le_mul_of_nonneg_right hl ht.le,mul_le_mul_of_nonneg_right hm ht.le]
    · simp only [separate,ite_eq_right hei,ite_eq_right hej,dust,gate,smul_smul]
    · intro i
      simp [separate,hei,hej,dust]
  rw [unforced_fragment k hu,toll,ite_eq_right hu,mul_one]
  by_cases hei : k = r.first
  · have hej : k ≠ r.last := hei ▸ r.sep
    rw [ite_eq_left hei,ite_eq_right hej,mul_one]
    apply cost_atom _ _ ha zero_le_one _ _ hz (by unfold verticalPrice; positivity)
      (by linarith only [hm])
    · simp [collect,hei]
    · intro i; simp [collect,hei]
  rw [ite_eq_right hei,mul_one]
  by_cases hej : k = r.last
  · rw [ite_eq_left hej]
    apply cost_atom _ _ hb zero_le_one _ _ hz (by unfold verticalPrice; positivity)
      (by linarith only [hm])
    · simp [collect,hej,r.sep.symm]
    · intro i; simp [collect,hej]
  rw [ite_eq_right hej,mul_one,marks_eq (traffic hr hs) hw hc (fun _ => hei) (fun _ => hej) hu]
  simp only [collect,ite_eq_right hei,ite_eq_right hej]
  exact ⟨_,_,ordinary_cover _ _ _ _ _ _ _ hf hn,hp _ _,hp _ _⟩

theorem tape_cost (he : side n = m+m) (hm : 0 < m) :
    ∑ R : Tape n X, |partialSum (sel (W := W)) (contribution r A B δ t U μ β u R) F| ≤
      16*z * ∏ i ∈ F, cost a (u*β*t) i := by
  simp_rw [fragment_sum]
  choose p q kh using (fun k => tape_price hw ha hb hr hc hs hv hz hf hl hn ht hp k)
  have hu := envelope_cycle (p := p) (q := q) he hm (toll_nn r F a _ ht.le)
    (fun i => (kh i).1) (fun i => (kh i).2.1) (fun i => (kh i).2.2)
  rw [toll_prod r a _ hw] at hu
  exact hu.trans_eq (by ring)

end AH.Records
