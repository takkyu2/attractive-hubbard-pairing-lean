module

public import Pairing.ScanClass
import Mathlib.Tactic.Linarith

/-! # Connecting one extra site to a linked set and enlarging its density constant -/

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

theorem linked.add_point (hp : linked P) (hx : x ∈ P) (h : dist x y ≤ 1) :
    linked (insert y P) := by
  refine ⟨⟨y,mem_insert_self ..⟩,?_⟩
  intro V hv
  have ha (z) (hz : z ∈ insert y P) : x ∈ V ↔ z ∈ V := by
    rcases mem_insert.mp hz with rfl|hz
    · exact hv _ (mem_insert_of_mem hx) _ (mem_insert_self ..) h
    exact hp.2 _ (hv.down (subset_insert ..)) _ hx _ hz
  exact fun a a' b b' => (ha a a').symm.trans (ha b b')

theorem linked.across (hp : linked P) (hx : x ∈ P) (y : Site n) :
    ∃ Q, linked Q ∧ P ⊆ Q ∧ y ∈ Q ∧ Q.card ≤ P.card + dist x y := by
  by_cases he : x = y
  · exact ⟨P,hp,Subset.rfl,he ▸ hx,Nat.le_add_right ..⟩
  obtain ⟨z,hz,ha⟩ := approach he
  obtain ⟨Q,hq,h₁,h₂,h₃⟩ := hp.across hx z
  exact ⟨_,hq.add_point h₂ ha,h₁.trans (subset_insert ..),mem_insert_self ..,
    (card_insert_le ..).trans (by omega)⟩
termination_by dist x y

theorem rich.expand (hp : rich K D P) (hx : x ∈ P) (hy : dist x y ≤ P.card) :
    y ∈ cloud (2*K) D := by
  obtain ⟨Q,hq,hs,hz,he⟩ := hp.1.across hx y
  refine rich.into (P := Q) ⟨hq,?_⟩ hz
  have ha := hp.2.trans (Nat.mul_le_mul_left K (card_le_card (inter_subset_inter_right hs)))
  rw [mul_assoc]
  omega

theorem linked.enlarge (hp : linked P) (hs : P ⊆ D) (hx : x ∈ P) (hy : dist x y ≤ P.card) :
    y ∈ cloud 2 D :=
  rich.expand (K := 1) ⟨hp,by rw [inter_eq_left.mpr hs,one_mul]⟩ hx hy

theorem singleton_link (x : Site n) : linked {x} := by
  refine ⟨singleton_nonempty _,?_⟩
  intro V _ a ha b hb
  rw [mem_singleton.mp ha,mem_singleton.mp hb]

theorem cloud_near (hx : x ∈ D) (h : dist x y ≤ 1) : y ∈ cloud 2 D :=
  (singleton_link x).enlarge (singleton_subset_iff.mpr hx) (mem_singleton_self _) (by simpa using h)

theorem ends_near (P : Finset (Site n)) : ends (incident P) ⊆ cloud 2 P := by
  intro z hz
  obtain ⟨e,he,rfl|rfl⟩ := ends_mem.mp hz
  · rcases incident_iff.mp he with h|h
    · exact cloud_near h (by simp)
    exact cloud_near h (by rw [dist_symm]; exact unit _)
  rcases incident_iff.mp he with h|h
  · exact cloud_near h (unit _)
  exact cloud_near h (by simp)

end AH.Park
