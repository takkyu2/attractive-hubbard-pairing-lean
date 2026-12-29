module

public import Pairing.CubeLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A witness for rejection at one of the two fixed ends -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

open Route
variable {E : Type} [Fintype E] {u v : E → Cell n} {M L : Map n u v a b}
  {W : Finset E} {j : E} {d : ℕ} {δ : ℝ}

def alert (U : Finset (Cell n)) (a : Cell n) :=
  ∃ P, linked P ∧ P ⊆ U ∧ ∃ x ∈ P, gap x a ≤ 64*P.card

theorem lonely (ha : a ∈ U) : alert U a := by
  refine ⟨{a},⟨singleton_nonempty _,?_⟩,singleton_subset_iff.mpr ha,a,mem_singleton_self _,by simp⟩
  intro V _ x hx y hy
  rw [mem_singleton.mp hx,mem_singleton.mp hy]

omit [Fintype E] in
theorem Contains.far (h : Contains M W U) (hs : Slope M) (x : Site n)
    (hn : ¬ alert U (M.loc x)) : Detour.far (Park.ends (M.blocked W)) x := by
  intro P hp y hy
  by_contra! he
  refine hn ⟨_,hs.link hp.chain,image_subset_iff.mpr (fun _ hz =>
    h.lift _ (hp.inside hz)),_,mem_image_of_mem _ hy,?_⟩
  rw [card_image_of_injective _ hs.inj]
  exact (hs.lip y x).trans (by omega)

omit [Fintype E] in
theorem Contains.ok (h : Contains M W U) (hs : Slope M)
    (ha : ¬ alert U a) (hb : ¬ alert U b) : M.ok W :=
  M.accept ⟨fun hh => ha (lonely (h.first hh)),fun hh => hb (lonely (h.last hh)),
    h.far hs M.r (by rw [M.left]; exact ha),h.far hs M.s (by rw [M.right]; exact hb)⟩

def alarms (a : Cell n) :=
  univ.filter fun P : Finset (Cell n) => linked P ∧ ∃ x ∈ P, gap x a ≤ 64*P.card

def growth := 129^4 * choices

theorem tube_card (x : Cell n) (l : ℕ) : (ball x (64*l)).card ≤ (129^4)^l := by
  have hh : 128*l+1 ≤ 129^l := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ]; omega
  apply (ball_card x _).trans
  rw [← pow_mul,mul_comm 4,pow_mul]
  exact Nat.pow_le_pow_left (by omega) _

theorem alarm_count (a : Cell n) (l : ℕ) :
    ((alarms a).filter fun P => P.card = l).card ≤ growth^l := by
  have hs : ((alarms a).filter fun P => P.card = l) ⊆
      (ball a (64*l)).biUnion fun x => trail x (2*l) := by
    intro P hp
    obtain ⟨ha,rfl⟩ := mem_filter.mp hp
    obtain ⟨hl,x,hx,hd⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨x,inside.mpr (by rw [reverse]; exact hd),hl.walk hx⟩
  apply (card_le_card hs).trans
  refine card_biUnion_le.trans ((sum_le_sum (fun x _ => trail_size x (2*l))).trans ?_)
  rw [sum_const,smul_eq_mul,growth,mul_pow,choices,← pow_mul (33^4) 2 l]
  exact Nat.mul_le_mul_right _ (tube_card a l)

end AH.Cubic
