module

public import Pairing.CubeShade
import Mathlib.Tactic.Linarith

/-! # Charging two jointly inspected boundaries and the fixed ends to one mark -/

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

open QXY.Dipole
variable {c₀ : Site n} {e f : Bond n}

variable {F G : Site n → Cell n} {I : Type} {Z : Finset I}
  {loc : I → Cell n} {cost : I → ℕ}

def grant (F G : Site n → Cell n) (a b x : Cell n) (l : ℕ) :=
  border F x l ∪ border G x l ∪ ({a,b} : Finset (Cell n)).filter (fun y => gap y x ≤ 99*l)

def width := 5100

theorem grant_size (F G : Site n → Cell n) (a b x : Cell n) (hl : 0 < l) :
    (grant F G a b x l).card ≤ width*l := by
  have he : (({a,b} : Finset (Cell n)).filter (fun y => gap y x ≤ 99*l)).card ≤ 2 :=
    (card_filter_le ..).trans ((card_insert_le ..).trans (by simp))
  unfold width grant
  refine (card_union_le ..).trans ?_
  have := card_union_le (border F x l) (border G x l)
  have := border_card F x hl
  have := border_card G x hl
  omega

theorem grant_near (hf : Upper F) (hg : Upper G) (hl : 0 < l)
    (hy : y ∈ grant F G a b x l) : gap y x ≤ width*l := by
  unfold width
  rcases mem_union.mp hy with he|he
  · rcases mem_union.mp he with he|he
    · exact (border_near hf he hl).trans (by omega)
    exact (border_near hg he hl).trans (by omega)
  exact (mem_filter.mp he).2.trans (by omega)

theorem grant_symm (F G : Site n → Cell n) (a b x : Cell n) (l : ℕ) :
    grant G F a b x l = grant F G a b x l := by rw [grant,grant,union_comm (border G x l)]

def holes (F : Site n → Cell n) (Z : Finset I) (loc : I → Cell n) (cost : I → ℕ) :=
  Z.biUnion fun i => shade F (loc i) (cost i)

def walls (F G : Site n → Cell n) (a b : Cell n) (Z : Finset I)
    (loc : I → Cell n) (cost : I → ℕ) :=
  Z.biUnion fun i => grant F G a b (loc i) (cost i)

theorem walls_symm (F G : Site n → Cell n) (a b : Cell n) (Z : Finset I)
    (loc : I → Cell n) (cost : I → ℕ) :
    walls G F a b Z loc cost = walls F G a b Z loc cost := by
  unfold walls
  simp only [grant_symm G F]

theorem rim_one (h : Detour.rim (holes F Z loc cost) e) :
    ∃ i ∈ Z, Detour.rim (shade F (loc i) (cost i)) e := by
  by_contra! hn
  apply h
  simp only [holes,mem_biUnion]
  exact exists_congr fun i => and_congr_right fun hi => not_not.mp (hn i hi)

theorem stop (h : Detour.rim (holes F Z loc cost) e) (he : dist e.1 c₀ ≤ 2)
    (G : Site n → Cell n) (a b : Cell n) : F c₀ ∈ walls F G a b Z loc cost := by
  obtain ⟨i,hi,hr⟩ := rim_one h
  exact mem_biUnion.mpr ⟨i,hi,mem_union_left _ (mem_union_left _ (border_mem hr he))⟩

theorem protect (h : c₀ ∈ holes F Z loc cost) (hf : Upper F) (ha : F c₀ ∈ ({a,b} : Finset _))
    (G : Site n → Cell n) : F c₀ ∈ walls F G a b Z loc cost := by
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,hi,mem_union_right _ (mem_filter.mpr ⟨ha,shade_near hf he⟩)⟩

end AH.Cubic
