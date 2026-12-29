module

public import Pairing.PreparedLaw
public import Pairing.EmptyFaces
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Many simultaneous tests of stationarity with a price depending on total duration -/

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

def motionAt (F : J → C) (c : C) (S A : Finset (Coord n)) (R : Tape n J) :=
  ∃ b : Bin n, b.indices ⊆ S ∧ b.indices ⊆ A ∧ ¬stays F c b R

omit [Fintype C] [Nonempty C] [Fintype I] [Fintype X] in
theorem motionAt.fails {c : C} {S A : Finset (Coord n)} {R : Tape n J}
    {z : State J n} (hl : legal e δ S z R) (hm : motionAt F c S A R)
    (D : B → Finset (Coord n)) (a r : ℝ) [Fintype B] :
    fails F c S A D z a r := by
  obtain ⟨b,hb,hs,hn⟩ := hm
  have hh : jumps F c b.indices z false ≠ ∅ :=
    fun h => hn (static_read F c b hl hb h)
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hh
  have he := mem_inter.mp (counted F c hl hb false hv)
  exact .inr (.inr (.inl ⟨v,he.1,.inr (hs he.2)⟩))

theorem sentry_sample (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hr : 4 ≤ r) (hg : r ≤ premium t U (Fintype.card I) M)
    (hE : 0 ≤ E) (hq : 0 < q) (hε : 0 < ε)
    (hp : regionPrice M (Fintype.card I) (6*E+1) ≤ r*(q/64)) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n))
      (A : C → Finset (Coord n)) (f : Tape n J → ℝ),
      N = side n → side n = m+m → (border S).card ≤ 2 → duration S τ₀ ≤ E →
      (∀ c, r^2 * duration (S ∩ A c) τ₀ ≤ 1) →
      (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ R, 0 < f R → ∀ c, motionAt F c S (A c) R) →
      sample e S δ t U μ β i f ≤ Z δ t U μ β * q^Fintype.card C + ε := by
  have h₀ : (Fintype.card Unit:ℝ) ≤ r := by simp; linarith
  filter_upwards [record_bound e i hs ht hU hcold hμ hβ hF hw hm hr hg h₀ hε]
    with N h n m S A f he he' hb h₁ h₂ h₃ h₄ hf
  refine (h n m S (6*E+1) A (fun _ _ => ∅) (fun _ _ _ => False) f he he'
    (by linarith) ?_ h₃ h₄ ?_ ?_).trans
    (add_le_add (geometric hw hb (by positivity) (by linarith) hq hp δ t U μ β) le_rfl)
  · intro c _
    have hv : duration (∅ : Finset (Coord n)) τ₀ = 0 := by simp [duration]
    rw [inter_empty,hv,mul_zero,add_zero]
    linarith only [h₁,h₂ c,hE]
  · intros
    simp [chance]
  intro z R hR hR' c hn
  exact hn (motionAt.fails e hR (hf _ hR' c) _ _ _)

end AH.Census.Group
