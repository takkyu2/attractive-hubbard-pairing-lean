module

public import Pairing.ScanMiss

/-! # A deterministic choice of the next observation based on sector data alone -/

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

def ask (m h : ℕ) (F R : Finset (Bond n)) (u : Field n) (S : Finset (Bond n)) :=
  ¬S ⊆ R ∧
    (S = shield h F (restrict R u) ∨
      (∃ x e, Fails m h F (restrict R u) x ∧ Nearest R x e ∧ S = {e}) ∨
      ∃ W, Debt (2*h) R u W ∧ S = foot W)

def select {α : Type} [EmptyCollection α] (P : α → Prop) : α :=
  if h : ∃ a, P a then Classical.choose h else ∅

def more (m h : ℕ) (F R : Finset (Bond n)) (u : Field n) :=
  select (ask m h F R u)

theorem shares.more_eq (hs : shares R u v) : more m h F R u = more m h F R v := by
  apply congrArg select
  funext S
  apply propext
  unfold ask
  simp only [hs.visible,hs.debt]

theorem asking (ha : ∃ S, ask m h F R u S) : ask m h F R u (more m h F R u) := by
  rw [more,select,dite_eq_left ha]
  exact Classical.choose_spec ha

theorem more_cases (m h : ℕ) (F R : Finset (Bond n)) (u : Field n) :
    ask m h F R u (more m h F R u) ∨ more m h F R u = ∅ := by
  by_cases ha : ∃ S, ask m h F R u S
  · exact .inl (asking ha)
  exact .inr (by rw [more,select,dite_eq_right ha])

theorem finished (hw : works m h F u) (he : more m h F R u ⊆ R) :
    ∃ v, shares R u v ∧ Base m h F R v := by
  have hn (S) (hs : ask m h F R u S) : False := (asking ⟨_,hs⟩).1 he
  obtain ⟨v,hv,hv'⟩ := no_debt (h := 2*h) (R := R) (u := u) fun W hd =>
    hn _ ⟨hd.new_edge,.inr (.inr ⟨W,hd,rfl⟩)⟩
  refine ⟨v,hv,hv',?_,?_⟩
  · rw [← hv.visible]
    by_contra hh
    exact hn _ ⟨hh,.inl rfl⟩
  rw [← hv.visible]
  by_contra hh
  obtain ⟨x,hx⟩ := find_failure hw hh
  obtain ⟨e,he⟩ := hx.pick hw
  exact hn {e} ⟨fun hs => he.unseen (hs (mem_singleton_self _)),.inr (.inl ⟨x,e,hx,he,rfl⟩)⟩

end AH.Park
