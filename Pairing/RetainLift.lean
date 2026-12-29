module

public import Pairing.RetainReady

/-! # Lifting observations through inert sites with an explicit empty slot for a move -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {X I J J' C C' B : Type} {n : ℕ} {e : J ↪ X} {e' : J' ↪ X}
  {F : J → C} {F' : J' → C'} {c : C} {c' : C'} {S P : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J'} {v : Bool} {l : ℕ}
  {K L h : ℕ} {t U β η : ℝ} {V : Finset (Fin (side n))}
local notation "Φ" => projected e S T
local notation "Ψ" => projected e' S T

namespace Retain
variable (r : Retain e e' F F' c c') [Fintype B] [AddCommGroup X] {δ : I → X}
  {d x : ℝ}

variable {a : Arc X I} {u w : Bits J'}
local notation "Φ₁" => (stays F c b Φ)
local notation "Ψ₁" => (stays F' c' b Ψ)
local notation "Φ₂" => (room F c b Φ)
local notation "Ψ₂" => (room F' c' b Ψ)
local notation "Φ₃" => (frequent F c b Φ)
local notation "Ψ₃" => (frequent F' c' b Ψ)
local notation "Φ₅" => (Passage e δ F c b Φ)
local notation "Ψ₅" => (Passage e' δ F' c' b Ψ)
include r

omit [AddCommGroup X] in
def expand (u : Bits J') : Bits J := fun i => if h : ∃ j, r.ix j = i then u h.choose else false

omit [AddCommGroup X] in
theorem expand_apply (j : J') : r.expand u (r.ix j) = u j := by
  have he : ∃ i, r.ix i = r.ix j := ⟨j,rfl⟩
  rw [expand,dite_eq_left he,r.ix.injective he.choose_spec]

omit [AddCommGroup X] in
theorem lift_quiet (hs : Ψ₁) : Φ₁ := by
  obtain ⟨u,hu⟩ := hs
  refine ⟨r.expand u,fun i hi l v hv => ?_⟩
  obtain ⟨j,hj,rfl⟩ := r.up i hi
  rw [expand_apply]
  exact hu j hj l v (r.marks.mpr hv)

omit [AddCommGroup X] in
theorem lift_pins (hf : Ψ₃ L) : Φ₃ L := by
  intro i hi m hm
  obtain ⟨j,hj,rfl⟩ := r.up i hi
  obtain ⟨l,p,h₁,h₂,h₃⟩ := hf _ hj m hm
  exact ⟨l,p,h₁,h₂,r.marks.mp h₃⟩

omit [AddCommGroup X] in
theorem lift_space (hr : Ψ₂ l h) : Φ₂ l h := by
  intro j hj
  obtain ⟨j',hj',rfl⟩ := r.up j hj
  obtain ⟨⟨i,p,hi,hi'⟩,⟨k,q,hk,hk'⟩,hm⟩ := hr _ hj'
  exact ⟨⟨i,p,r.marks.mp hi,hi'⟩,⟨k,q,r.marks.mp hk,hk'⟩,
    fun a v hv => hm a v (r.marks.mpr hv)⟩

theorem lift_move (hp : Ψ₅ l a u w) (he : Φ (b.slot l) = none) :
    Φ₅ l a (r.expand u) (r.expand w) := by
  refine ⟨hp.mem,he,?_,?_,?_⟩
  · intro j hj
    obtain ⟨j',hj',rfl⟩ := r.up j hj
    rw [r.same,expand_apply,expand_apply]
    exact hp.shift _ hj'
  · obtain ⟨j,hj,hj'⟩ := hp.alters
    exact ⟨_,r.down _ hj,by rwa [expand_apply,expand_apply]⟩
  intro j hj i p hm
  obtain ⟨j',hj',rfl⟩ := r.up j hj
  rw [expand_apply,expand_apply]
  exact hp.follow _ hj' i p (r.marks.mpr hm)

end Retain
end AH.Census.Group
