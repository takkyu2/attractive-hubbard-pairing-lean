module

public import Pairing.ScanPath
public import Pairing.ScanPay
import Mathlib.Tactic.Linarith

/-! # Whenever a visible repair fails, some unread bond touches the true component -/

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

def Fails (m h : ℕ) (F : Finset (Bond n)) (o : Field n) (x : Site n) :=
  ∃ P, Island (area h o) P ∧ x ∈ P ∧ ¬ possible P (incident P \ F) m o

theorem find_failure (hw : works m h F u) (hn : ¬works m h F (restrict R u)) :
    ∃ x, Fails m h F (restrict R u) x := by
  by_contra! h
  refine hn ⟨fun e he => by simp [restrict,hw.1 e he],fun P hp => ?_⟩
  obtain ⟨x,hx⟩ := hp.chain.1
  exact Classical.byContradiction fun hh => h x ⟨_,hp,hx,hh⟩

theorem Fails.missing (hf : Fails m h F (restrict R u) x) (hw : works m h F u) :
    ∃ Q, Island (area h u) Q ∧ x ∈ Q ∧ ∃ e ∈ incident Q, e ∉ R := by
  obtain ⟨P,hp,hx,hn⟩ := hf
  have hu := restrict_area h R u
  have hq := island (hu (hp.inside hx))
  let Q := component (area h u) x
  have ha : x ∈ Q := self_mem (hu (hp.inside hx))
  refine ⟨Q,hq,ha,?_⟩
  by_contra! hc
  have hs : incident Q \ F ⊆ R := fun _ he => hc _ (mem_sdiff.mp he).1
  have ht : Q ⊆ area h (restrict R u) := by
    have hd := monotone h u hs
    rwa [subarea hq hw.1] at hd
  have hh : P = Q := hp.eq ⟨hq.chain,ht,hq.closed.down hu⟩ hx ha
  apply hn
  rw [hh]
  exact (possible_congr (fun e he => show restrict R u e = u e from ite_eq_left (hs he))).mpr
    (hw.2 Q hq)

def gap (x : Site n) (e : Bond n) := min (dist x (tail e)) (dist x (head e))

structure Nearest (R : Finset (Bond n)) (x : Site n) (e : Bond n) : Prop where
  unseen : e ∉ R
  minimum : ∀ a ∉ R, gap x e ≤ gap x a

theorem Fails.pick (hf : Fails m h F (restrict R u) x) (hw : works m h F u) :
    ∃ e, Nearest R x e := by
  obtain ⟨_,_,_,a,_,ha⟩ := hf.missing hw
  obtain ⟨e,he,hh⟩ := exists_min_image (univ \ R) (gap x)
    ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩
  exact ⟨e,(mem_sdiff.mp he).2,fun i hi => hh _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩)⟩

theorem Fails.cost (hf : Fails m h F (restrict R u) x) (hw : works m h F u)
    (hn : Nearest R x e) : ends {e} ⊆ cloud 2 (area h u) := by
  obtain ⟨Q,hq,hx,a,ha,he⟩ := hf.missing hw
  have hm : gap x e < Q.card := by
    apply lt_of_le_of_lt (hn.minimum _ he)
    rcases incident_iff.mp ha with ht|ht
    · exact lt_of_le_of_lt (min_le_left ..) (hq.chain.diameter hx ht)
    exact lt_of_le_of_lt (min_le_right ..) (hq.chain.diameter hx ht)
  have h₁ := unit e
  have h₂ := dist_tri x (tail e) (head e)
  have h₃ := dist_tri x (head e) (tail e)
  rw [dist_symm (head e)] at h₃
  unfold gap at hm
  intro z hz
  obtain ⟨b,hb,hs⟩ := ends_mem.mp hz
  rw [mem_singleton.mp hb] at hs
  apply hq.chain.enlarge hq.inside hx
  rcases hs with rfl|rfl <;> omega

end AH.Park
