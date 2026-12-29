module

public import Pairing.SentryLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # One joint estimate for an illegible scan or motion in a reserved set of bins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records


open Filter Topology
variable {J X I C B : Type} [Fintype C] [Nonempty C] [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (i : I) {δ : I → X} {F : J → C}
  {n : ℕ} {t U μ β ε r E D q η : ℝ} {M K : ℕ}
local notation "τ₀" => (β*scale t U)
local notation "W" => Sweep.Panel.original δ t U μ β i

variable [Fintype B] {S P : Finset (Coord n)} {G : B → Bin n} {c : C}
    {z : State J n} {a : ℝ} {L h : ℕ} {R : Tape n J}

omit [Fintype C] [Nonempty C] in
theorem unspoiled (hn : ¬fails F c S (allGuards G L ∪ P)
    (fun b => (G b).indices) z a r) : ¬spoiled F c G S z L a r := by
  rintro (h|h|⟨j,hj,h⟩|h)
  · exact hn (.inl h)
  · exact hn (.inr (.inl h))
  · exact hn (.inr (.inr (.inl ⟨j,hj,h.imp_right (mem_union_left _)⟩)))
  exact hn (.inr (.inr (.inr h)))

omit [Fintype C] [Nonempty C] [Fintype X] [Fintype I] in
theorem quiet_of_legal (hl : legal e δ S z R)
    (hn : ¬fails F c S (allGuards G L ∪ P)
      (fun b => (G b).indices) z a r) : ¬motionAt F c S P R := by
  rintro ⟨b,hb,hp,h⟩
  have hm : motionAt F c S (allGuards G L ∪ P) R :=
    ⟨b,hb,hp.trans subset_union_right,h⟩
  exact hn (motionAt.fails e hl hm _ _ _)

theorem guard_join {τ : ℝ} (ht : 0 ≤ τ)
    (hg : r^2 * duration (S ∩ allGuards G L) τ ≤ 1)
    (hp : r^2 * duration (S ∩ P) τ ≤ 1) :
    r^2 * duration (S ∩ (allGuards G L ∪ P)) τ ≤ 2 := by
  rw [inter_union_distrib_left]
  have h₀ (A B : Finset (Coord n)) : duration (A ∪ B) τ ≤ duration A τ + duration B τ := by
    rw [duration,duration,duration,← add_mul,← add_mul,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_union_le ..)) (by unfold dt; positivity)) ht
  refine (mul_le_mul_of_nonneg_left (h₀ _ _) (sq_nonneg r)).trans ?_
  rw [mul_add]
  linarith only [hg,hp]

variable [Nonempty B]
theorem sentry_mesh (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hr : 4 ≤ r) (hg : r ≤ premium t U (Fintype.card I) M)
    (hb : (Fintype.card B:ℝ) ≤ r) (hε : 0 < ε)
    (hE : 0 ≤ E) (hq : 0 < q)
    (hp : regionPrice M (Fintype.card I) (6*E+2) ≤ r*(q/64)) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (d η : ℝ)
      (D : C → B → Bin n) (P : C → Finset (Coord n)) (K L h : ℕ) (f : Tape n J → ℝ),
      N = side n → side n = m+m → (border S).card ≤ 2 → duration S τ₀ ≤ E →
      (∀ c b, r * duration (D c b).indices τ₀ ≤ 2*E) →
      (∀ c, r^2 * duration (S ∩ allGuards (D c) L) τ₀ ≤ 1) →
      (∀ c, r^2 * duration (S ∩ P c) τ₀ ≤ 1) →
      (∀ c, Mesh (D c) S M K L h (dt N*(β*U/2)) η d r) →
      (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ R, 0 < f R → ∀ c, ¬ (Legible e δ F c (D c) R K L h (dt N*(β*U/2)) η ∧
        ¬motionAt F c S (P c) R)) →
      sample e S δ t U μ β i f ≤ Z δ t U μ β * q^Fintype.card C + ε := by
  filter_upwards [record_bound e i hs ht hU hcold hμ hβ hF hw hm hr hg hb hε]
    with N hh n m S d η D P K L h f he he' h₀ h₁ h₂ h₃ h₄ hD hf hg' hf'
  have hx : 0 < dt N*(β*U/2) := by rw [he]; unfold dt; positivity
  refine (hh n m S (6*E+2) (fun c => allGuards (D c) L ∪ P c) (fun c b => (D c b).indices)
    (fun z c => inaccurate F c (D c) z S L h (dt N*(β*U/2)) η) f he he'
    (by linarith only [h₁,hE]) ?_ hf hg' ?_ ?_).trans
    (add_le_add (geometric hw h₀ (by positivity) (by linarith only [hr]) hq hp δ t U μ β) le_rfl)
  · intro c b
    rw [inter_eq_right.mpr ((hD c).plan.sub b)]
    linarith only [guard_join (by unfold scale; positivity) (h₃ c) (h₄ c),h₁,h₂ c b]
  · exact fun z c hn => (hD c).pay c hw hx (unspoiled hn)
  intro z R hl hp c hn
  exact of_not_not fun hd => hf' R hp c
    ⟨(hD c).identify e c hl (unspoiled hn) hd,quiet_of_legal e hl hn⟩

end AH.Census.Group
