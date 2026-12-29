module

public import Pairing.DiffEnds

/-! # Connected support of obstructions with and without pins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Park
open QXY QXY.Ray QXY.Dipole Function

variable {n r s : ℕ} {x y z a b : Site n} {e : Bond n}
  {A B C D P Q U V : Finset (Site n)} {l l' : List (Site n)}

variable {h m : ℕ} {u v : Bond n → ℤ} {S F T : Finset (Bond n)}

variable {g : Height n} {i j : ℤ} {d : Bool} {K : ℕ} {c : Site n}

variable {W W' : Finset (Turn n)} {t : Turn n} {L R : Finset (Bond n)} {p : Field n}

def foot (W : Finset (Turn n)) := W.image Prod.fst

theorem foot_mem : e ∈ foot W ↔ ∃ i, (e,i) ∈ W := by
  simp [foot]

def points (W : Finset (Turn n)) := ends (foot W)

theorem points_mem : x ∈ points W ↔
    ∃ a ∈ W, x = (network n).src a ∨ x = (network n).dst a := by
  rw [points,ends_mem]
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨i,hi⟩ := foot_mem.mp he
    refine ⟨_,hi,?_⟩
    cases i <;> simp [network,or_comm] at hx ⊢ <;> exact hx
  rintro ⟨⟨e,i⟩,hi,hx⟩
  refine ⟨e,foot_mem.mpr ⟨_,hi⟩,?_⟩
  cases i <;> simp [network,or_comm] at hx ⊢ <;> exact hx

theorem points_src (ht : t ∈ W) : (network n).src t ∈ points W :=
  points_mem.mpr ⟨_,ht,.inl rfl⟩

theorem points_dst (ht : t ∈ W) : (network n).dst t ∈ points W :=
  points_mem.mpr ⟨_,ht,.inr rfl⟩

structure Passage (W : Finset (Turn n)) (x y : Site n) : Prop where
  used : W.Nonempty
  move : ∀ (V : Site n → Prop), (∀ a ∈ W, V ((network n).src a) → V ((network n).dst a)) →
    V x → V y ∧ ∀ a ∈ W, V ((network n).src a) ∧ V ((network n).dst a)

theorem passage {q : Turn n → Prop}
    (h₁ : (network n).Trail q ((network n).src t) x W)
    (h₂ : (network n).Trail q y ((network n).dst t) W') :
    Passage (W ∪ insert t W') x y := by
  have hm := mem_union_right W (mem_insert_self t W')
  refine ⟨⟨_,hm⟩,?_⟩
  intro V hv hx
  obtain ⟨h₁',ha⟩ := h₁.propagate (P := V) (fun _ he => hv _ (mem_union_left _ he)) hx
  have hd := hv t hm h₁'
  obtain ⟨hy,hb⟩ := h₂.propagate (P := V)
    (fun _ he => hv _ (mem_union_right _ (mem_insert_of_mem he))) hd
  refine ⟨hy,fun a he => ?_⟩
  rcases mem_union.mp he with h|h
  · exact ha a h
  rcases mem_insert.mp h with rfl|h
  · exact ⟨h₁',hd⟩
  exact hb a h

theorem Passage.ends_in (h : Passage W x y) : x ∈ points W ∧ y ∈ points W := by
  obtain ⟨t,ht⟩ := h.used
  obtain ⟨hy,he⟩ := h.move (fun z => x ∈ points W ↔ z ∈ points W)
    (fun _ ha i => i.trans (iff_of_true (points_src ha) (points_dst ha))) Iff.rfl
  have hx := (he t ht).1.mpr (points_src ht)
  exact ⟨hx,hy.mp hx⟩

theorem Passage.chain (h : Passage W x y) : linked (points W) := by
  refine ⟨⟨x,h.ends_in.1⟩,?_⟩
  intro V hv
  have he := (h.move (fun z => x ∈ V ↔ z ∈ V) (fun a ha i =>
    i.trans (hv _ (points_src ha) _ (points_dst ha) (step_near _))) Iff.rfl).2
  have ha (z) (hz : z ∈ points W) : x ∈ V ↔ z ∈ V := by
    obtain ⟨a,ha,rfl|rfl⟩ := points_mem.mp hz
    · exact (he a ha).1
    exact (he a ha).2
  exact fun a a' b b' => (ha a a').symm.trans (ha b b')

theorem circuit_chain (h : (network n).Circuit W) : linked (points W) := by
  obtain ⟨a,T,q,ht,rfl⟩ := h
  have he := passage (t := a) (q := q) .nil ht
  rw [empty_union] at he
  convert he.chain using 1
  congr 5
  exact Subsingleton.elim ..

end AH.Park
