module

public import Pairing.RouteGraph

/-! # Deterministic questions and admissible paths in a punctured lifted plane -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Route
open QXY.Ray

variable {V E : Type} [Fintype E] {u v : E → V} {a b x y : V} {S T R : Finset E}
  {e : E} {p q t t' : E → ℤ} {N : E → ℕ} {D : V → ℝ}

open QXY QXY.Dipole Detour
variable {n : ℕ} {W : Finset E}

structure Map (n : ℕ) (u v : E → V) (a b : V) extends Lift n u v where
  r : Site n
  s : Site n
  left : loc r = a
  right : loc s = b
  p : Stream n
  flow : sent p r s
  holes : Finset (Site n)

namespace Map
variable (M : Map n u v a b)

def blocked (S : Finset E) := univ.filter fun e : Bond n =>
  rim M.holes e ∨ (M.wire e ∈ S ∧ e.1 ∉ M.holes ∧ tip e ∉ M.holes)

def ask (W : Finset E) := M.edges (watch M.p (M.blocked W))
def roads (S : Finset E) := M.edges (exterior M.holes (usable M.p (M.blocked S)))

def passes (W : Finset E) :=
  M.r ∉ M.holes ∧ M.s ∉ M.holes ∧ far (Park.ends (M.blocked W)) M.r ∧
    far (Park.ends (M.blocked W)) M.s

def ok (S : Finset E) := Joins u v (M.roads S) a b

def route (S : Finset E) := take u v a b (M.roads S)

omit [Fintype E] in
theorem block_mono (h : S ⊆ W) : M.blocked S ⊆ M.blocked W := by
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.imp_right fun hh =>
    ⟨h hh.1,hh.2⟩⟩

omit [Fintype E] in
theorem accept (h : M.passes S) : M.ok S := by
  have he := detour M.flow h.2.2.1 h.2.2.2
  have ha := he.outside h.1 h.2.1 (fun e he hr =>
    (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,.inl hr⟩))
  have hb := M.joins ha
  rw [M.left,M.right] at hb
  exact hb

omit [Fintype E] in
theorem roads_out (S : Finset E) : Disjoint (M.roads S) S := by
  refine disjoint_left.mpr fun e he hs => ?_
  obtain ⟨f,hf,rfl⟩ := M.mem_edges.mp he
  obtain ⟨hm,hh⟩ := mem_filter.mp hf
  exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨mem_univ _,.inr ⟨hs,hh⟩⟩)

omit [Fintype E] in
theorem survey (hs : S ⊆ W) : M.roads S ⊆ M.ask W := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := M.mem_edges.mp he
  exact M.mem_edges.mpr ⟨_,watch_mono _ (M.block_mono hs)
    (mem_sdiff.mp (mem_filter.mp hf).1).1,rfl⟩

omit [Fintype E] in
theorem replay (hs : S ⊆ W) (ht : T ⊆ W)
    (he : ∀ e ∈ M.ask W, e ∈ S ↔ e ∈ T) : M.roads S = M.roads T := by
  unfold roads
  rw [usable_eq (M.block_mono hs) (M.block_mono ht) (fun f hf => ?_)]
  rw [blocked,blocked,mem_filter,mem_filter,he (M.wire f) (M.mem_edges.mpr ⟨f,hf,rfl⟩)]

theorem path (h : M.ok S) : Path u v a b (M.roads S) (M.route S) :=
  Joins.take_path h

theorem checked (h : M.ok S) (hs : S ⊆ W) : support (M.route S) ⊆ M.ask W :=
  (M.path h).2.2.trans (M.survey hs)

theorem safe (h : M.ok S) : Disjoint (support (M.route S)) S :=
  Disjoint.mono_left (M.path h).2.2 (M.roads_out S)

end Map
end AH.Route
