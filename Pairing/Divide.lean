module

public import Pairing.GateUnit
import Mathlib.Tactic.Abel

/-! # A product isometry with exact annihilation identities at every site -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Split
open Effective Tensor Copy
variable {X Y : Type} [Fintype X] [Fintype Y]
  {C : Iso X Y} {f : Y → X} {p : Y → ℝ} {q : X → ℝ}
  {S : Finset Y} {y : Y}
local notation "L" => Tensor.left (Fock X) (Fock Y)
local notation "R" => Tensor.right (Fock X) (Fock Y)

structure Partial (f : Y → X) (p : Y → ℝ) (q : X → ℝ) (S : Finset Y) (C : Iso X Y) extends
    Passive (S.image f) C where
  kept : ∀ j ∈ S, L (b (f j)) * C = q (f j) • (C * b (f j))
  taken : ∀ j ∈ S, R (b j) * C = p j • (C * b (f j))
  clear : ∀ j ∉ S, R (b j) * C = 0
  clean : ∀ j, R (mismatch j) * C = 0

theorem start (f : Y → X) (p : Y → ℝ) (q : X → ℝ) :
    Partial f p q ∅ (embed X Y) := by
  refine ⟨⟨embed_unit X Y,fun _ _ _ => ⟨left_embed _,left_embed _⟩,fun _ => left_embed _⟩,
    by simp,by simp,?_,?_⟩
  · intro y _
    rw [← aux_pair,Matrix.mul_assoc,aux_embed,Matrix.mul_zero]
  intro j
  have hn (s : Bool) : R (num s j) * embed X Y = 0 := by
    rw [← aux_num,Matrix.mul_assoc,aux_embed,Matrix.mul_zero]
  rw [mismatch_expand false,map_sub,map_add,map_add,map_mul,Matrix.sub_mul,Matrix.add_mul,
    Matrix.add_mul,Matrix.mul_assoc,hn,hn]
  simp

theorem through {G D : Matrix2 X Y} (hc : Commute D G) {r : ℝ} {B : Op X}
    (he : D * C = r • (C * B)) : D * (G*C) = r • (G*C*B) := by
  rw [← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,he,Matrix.mul_smul,Matrix.mul_assoc]

theorem thru_zero {G D : Matrix2 X Y} (hc : Commute D G) (he : D * C = 0) :
    D * (G*C) = 0 := by
  rw [← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,he,Matrix.mul_zero]

theorem next_pass {G : Matrix2 X Y} {B : Op X} (hc : Commute (L B) G) (he : Passes C B) :
    Passes (G*C) B := by
  rw [Passes,← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,he,Matrix.mul_assoc]

variable (hf : Function.Injective f) (hp : ∀ j, (p j)^2 + (q (f j))^2 = 1)
include hf hp

theorem extend (hu : y ∉ S) (h : Partial f p q S C) :
    Partial f p q (insert y S) (gate (f y) y (p y) (q (f y)) * C) := by
  have hn : f y ∉ S.image f := by simpa [hf.eq_iff] using hu
  have hv : Empty C y := ⟨h.clear _ hu,h.clean _⟩
  have ha := (h.fixed _ hn true).1.mul (h.fixed _ hn false).1
  change L (b (f y)) * C = C * b (f y) at ha
  refine ⟨⟨(gate_iso hv (hp y) (f y)).trans h.iso,?_,?_⟩,?_,?_,?_,?_⟩
  · intro z hz s
    rw [image_insert,mem_insert,not_or] at hz
    obtain ⟨k,l⟩ := comm_c (p y) (q (f y)) hz.1 s y
    exact ⟨next_pass k (h.fixed z hz.2 s).1,next_pass l (h.fixed z hz.2 s).2⟩
  · intro z
    exact next_pass (comm_left_s ..) (h.singles z)
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [← Matrix.mul_assoc,gate_left,Matrix.smul_mul,Matrix.mul_assoc,ha,Matrix.mul_assoc]
    exact through (comm_left_b _ _ (hf.ne (ne_of_mem_of_not_mem hj hu)) y) (h.kept _ hj)
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [gate_right hv,ha,Matrix.mul_assoc]
    exact through (comm_right_b _ _ (ne_of_mem_of_not_mem hj hu) _) (h.taken _ hj)
  · intro j hj
    rw [mem_insert,not_or] at hj
    exact thru_zero (comm_right_b _ _ hj.1 _) (h.clear _ hj.2)
  · intro j
    exact thru_zero (comm_right _ _ (even_bt ..) _) (h.clean j)

theorem partial_exists (S : Finset Y) : ∃ C, Partial f p q S C := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,start f p q⟩
  | @insert y S hy ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨_,extend hf hp hy hC⟩

end AH.Split
