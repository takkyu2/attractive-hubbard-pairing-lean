module

public import Pairing.LaneSum
public import Pairing.StageOrder

/-! # The diagonal term and the ordered returns in a fixed pair of intervals -/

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

local notation "fullAt" => (fun z => Piece.full (P z))
local notation "holdsAt" => stayBill (calm Λ A) (fun i => Sigma.fst (xs i)) (fun i => Sigma.fst (ys i)) fullAt wt
local notation "backAt" => returns (calm Λ A) (fun i => Sigma.fst (xs i)) (fun i => Sigma.fst (ys i)) fullAt wt

include h ha hd

theorem stay_value : holdsAt s =
    if p then (track T a).card * bias (dt N * β * (μ+U/2)) else 0 := by
  have hf : (P s).full = p := by rw [pieces,ha]; rfl
  have hh := lane_sum h ha ha hd (l := .inr a.site) rfl rfl
    (fun _ w => bias w) (by simp [bias])
  simp only [inter_self,sum_const,nsmul_eq_mul,rate,Sum.elim_inr,← mul_assoc] at hh
  change (if (P s).full then ∑ i ∈ 𝕃 s s, bias (wt i) else 0) = _
  rw [hf,hh]

include hb

theorem back_value {e : Arc X I} (hy : a.site = src δ e) (hx : b.site = dst δ e) :
    backAt s d = if q = true ∧ p = false then
      pairs (track T a ∩ track T b) (.inl e) (.inl (rev e)) (dt N * β * t) else 0 := by
  have hf : (P s).full = p := by rw [pieces,ha]; rfl
  have hg : (P d).full = q := by rw [pieces,hb]; rfl
  change (if (P d).full = true ∧ (P s).full = false then
    ∑ i ∈ 𝕃 s d, ∑ j ∈ 𝕃 d s, if i < j then wt i * wt j else 0 else 0) = _
  rw [hf,hg]
  split
  case isFalse => rfl
  have hi := lane_sum h ha hb hd (l := .inl e) hy hx
    (fun v w => ∑ j ∈ 𝕃 d s, if v < j.val then w * wt j else 0) (by simp)
  suffices (∑ i ∈ 𝕃 s d, ∑ j ∈ 𝕃 d s, if i.val < j.val then wt i * wt j else 0) =
      pairs (track T a ∩ track T b) (.inl e) (.inl (rev e)) (dt N * β * t) by
    exact this
  rw [hi,pairs]
  refine sum_congr rfl fun v _ => ?_
  have hj := lane_sum h hb ha hd (l := .inl (rev e))
    (show b.site = src δ (rev e) by rw [src_rev,hx])
    (show a.site = dst δ (rev e) by rw [dst_rev,hy])
    (fun u z => if gateSlot v (.inl e) < u then dt N * (β*t) * z else 0) (by simp)
  rw [inter_comm] at hj
  simpa only [rate,Sum.elim_inl,mul_assoc] using hj

omit hd in
theorem no_return (h₀ : ¬ ∃ e : Arc X I, a.site = src δ e ∧ b.site = dst δ e) :
    backAt s d = 0 := by
  rw [returns]
  split
  case isFalse => rfl
  rename_i hh
  apply sum_eq_zero
  intro i hi
  obtain ⟨_,he,hf⟩ := lane_info h ha hb hi
  cases hg : gate i with
  | inl e =>
    rw [hg] at he hf
    exact (h₀ ⟨e,he,hf⟩).elim
  | inr z =>
    rw [hg] at he hf
    have hx : (xs i).1 = (ys i).1 := by
      have hv := (decode i).2.2.2.1
      rw [hg] at hv
      have hw := (belongs h i).1
      have ht := unmarked (timed δ t U μ β T) i
      rw [hg] at hw
      obtain ⟨j,hj⟩ := (Placed.target_iff Λ (h.valid (ys i).1)
        (v := (i.val,z)) ht).mp hw
      have heq : xs i = ⟨(ys i).1,j⟩ := h.column_inj (hv.trans hj)
      rw [heq]
    have hm := (mem_filter.mp hi).2
    change (ys i).1 = s ∧ (xs i).1 = d at hm
    have hsd := hm.2.symm.trans (hx.trans hm.1)
    exact (Bool.false_ne_true (hh.1.symm.trans ((congrArg fullAt hsd).trans hh.2)).symm).elim

end AH.Sweep.Panel
