module

public import Pairing.SentryTail

/-! # Forgetting other observation sites without changing marks in a retained region -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records

variable {X I J J' C C' B : Type} {n : ℕ} {e : J ↪ X} {e' : J' ↪ X}
  {F : J → C} {F' : J' → C'} {c : C} {c' : C'} {S P : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J'} {v : Bool} {l : ℕ}
  {K L h : ℕ} {t U β η : ℝ} {V : Finset (Fin (side n))}
local notation "Φ" => projected e S T
local notation "Ψ" => projected e' S T

structure Retain (e : J ↪ X) (e' : J' ↪ X) (F : J → C) (F' : J' → C') (c : C) (c' : C') where
  ix : J' ↪ J
  same : ∀ j, e (ix j) = e' j
  down : ∀ j, F' j = c' → F (ix j) = c
  up : ∀ k, F k = c → ∃ j, F' j = c' ∧ ix j = k

namespace Retain
variable (r : Retain e e' F F' c c')
include r

theorem projected_iff (u : Coord n) :
    Ψ u = some (j,v) ↔ Φ u = some (r.ix j,v) := by
  unfold projected readout shown
  split
  · rw [observe_some,observe_some]
    simp only [lift,r.same]
  simp

theorem projected_free {u : Coord n} (hh : Φ u = none) : Ψ u = none := by
  cases he : Ψ u with
  | none => rfl
  | some p =>
    obtain ⟨j,v⟩ := p
    rw [(r.projected_iff _).mp he] at hh
    contradiction

theorem marks : b.marks Ψ j l v ↔ b.marks Φ (r.ix j) l v :=
  and_congr_right fun _ => r.projected_iff _

theorem pair (b : Bin n) (j k : J') :
    hits b Ψ j k = hits b Φ (r.ix j) (r.ix k) := by
  funext i
  simp only [hits,checkPair,present_iff,r.projected_iff]

theorem quiet (hs : stays F c b Φ) : stays F' c' b Ψ := by
  obtain ⟨u,hu⟩ := hs
  exact ⟨u ∘ r.ix,fun j hj l v hv => hu _ (r.down j hj) l v (r.marks.mp hv)⟩

theorem pins (hf : frequent F c b Φ L) : frequent F' c' b Ψ L := by
  intro j hj k hk
  obtain ⟨l,p,h₁,h₂,h₃⟩ := hf _ (r.down _ hj) k hk
  exact ⟨l,p,h₁,h₂,r.marks.mpr h₃⟩

theorem space (hr : room F c b Φ l h) : room F' c' b Ψ l h := by
  intro j hj
  obtain ⟨⟨i,p,hi,hi'⟩,⟨k,q,hk,hk'⟩,hm⟩ := hr _ (r.down _ hj)
  exact ⟨⟨i,p,r.marks.mpr hi,hi'⟩,⟨k,q,r.marks.mpr hk,hk'⟩,
    fun a v hv => hm a v (r.marks.mp hv)⟩

variable [AddCommGroup X] {δ : I → X}

theorem move (hr : regularBin e δ F c b Φ h) : regularBin e' δ F' c' b Ψ h := by
  rcases hr with hs | ⟨k,a,u,v,hw,hp⟩
  · exact .inl (r.quiet hs)
  refine .inr ⟨k,a,u ∘ r.ix,v ∘ r.ix,r.space hw,hp.mem,r.projected_free hp.empty,
    ?_,?_,?_⟩
  · intro j hj
    rw [← r.same]
    exact hp.shift _ (r.down _ hj)
  · obtain ⟨k,hk,hk'⟩ := hp.alters
    obtain ⟨j,hj,rfl⟩ := r.up k hk
    exact ⟨j,hj,hk'⟩
  exact fun j hj i p hm => hp.follow _ (r.down _ hj) i p (r.marks.mp hm)

end Retain
end AH.Census.Group
