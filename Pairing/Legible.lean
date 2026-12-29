module

public import Pairing.RateException
public import Pairing.SeamRead
import Mathlib.Tactic.Positivity

/-! # An observable criterion for ordinary motion and correct clock rates -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census.Group
open Records

variable {J X I C B : Type} [Fintype B] [AddCommGroup X] (e : J ↪ X) (δ : I → X)
  (F : J → C) (c : C) {n : ℕ} (D : B → Bin n)

structure Legible (R : Tape n J) (K L h : ℕ) (x η : ℝ) : Prop where
  read : ordinary e δ F c D R K L h
  join : coherent F c D R L
  rates : ∀ b {j k}, F j = c → F k = c → j ≠ k →
    |x*Renewal.power (hits (D b) R j k) - (D b).len| < 3*η*(D b).len

def clockToll (M K H B : ℕ) (q x d η : ℝ) :=
  (M:ℝ)*(q+K*H*x) + B*(M*(M*(384/(d*η^2))))

structure Mesh (S : Finset (Coord n)) (M K L h : ℕ) (x η d r : ℝ) : Prop where
  plan : Layout S D
  short : h+1 ≤ L
  count : r ≤ 2^K
  small : x*M ≤ η
  tol : η ≤ 1
  scale : 2 ≤ d
  bins : ∀ b, d ≤ x*(D b).len
  charge : r^2*clockToll M K (h+1) (Fintype.card B)
    ((allBlocks D L).card*Real.exp (-(x*L/2))) x d η ≤ 1

variable [Fintype J] {δ F D} {S : Finset (Coord n)} {K L h M : ℕ} {x η d a r : ℝ}
  {z : State J n} {R : Tape n J}

theorem Mesh.identify (hD : Mesh D S M K L h x η d r) (hl : legal e δ S z R)
    (hn : ¬spoiled F c D S z L a r)
    (hp : ¬inaccurate F c D z S L h x η (recordOf F R c)) :
    Legible e δ F c D R K L h x η :=
  ⟨recover F c hD.plan hl hD.count hD.short hn (fun hh => hp (.inl hh)),
    seam F c hD.plan hl hn,fun b _ _ hj hk hne =>
      all_rates F c D (fun hh => hp (.inr hh)) b hj hk hne⟩

theorem Mesh.pay (hD : Mesh D S M K L h x η d r) (hw : width F M) (hx : 0 < x)
    (hn : ¬spoiled F c D S z L a r) :
    r^2 * chance (trialLaw F c S z x) (inaccurate F c D z S L h x η) ≤ 1 := by
  apply le_trans _ hD.charge
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (chance_or (trial_nn _ _ _ _ hx.le) _ _).trans
  exact add_le_add
    (deficient_cost F c S _ _ z hw hx.le (hD.small.trans hD.tol) (hD.plan.blocks L)
      (few F c hD.count hn) (future_card h))
    (rate_cost F c D z hD.plan hw hx hD.small hD.tol hD.scale hD.bins)

variable [Fintype C] [Fintype X] [Fintype I] [Nonempty B]
  (i : I) {t U μ β ε : ℝ}

theorem legible_bound (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hr : 4 ≤ r) (hg : r ≤ premium t U (Fintype.card I) M)
    (hb : (Fintype.card B:ℝ) ≤ r) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (E d η : ℝ)
      (D : C → B → Bin n) (K L h : ℕ) (f : Tape n J → ℝ),
      N = side n → side n = m+m → duration S (β*scale t U) ≤ E →
      (∀ c b, 4 * duration S (β*scale t U) +
        r^2 * duration (S ∩ allGuards (D c) L) (β*scale t U) +
        r * duration (S ∩ (D c b).indices) (β*scale t U) ≤ E) →
      (∀ c, Mesh (D c) S M K L h (dt N*(β*U/2)) η d r) →
      (∀ R, 0 ≤ f R) → (∀ R, f R ≤ 1) →
      (∀ R, 0 < f R → ∀ c, ¬Legible e δ F c (D c) R K L h (dt N*(β*U/2)) η) →
      sample e S δ t U μ β i f ≤
        (2*Z δ t U μ β) * (2*(r⁻¹)^Fintype.card C * ceilingCost S E (Fintype.card I) M J) + ε := by
  filter_upwards [record_bound e i hs ht hU hcold hμ hβ hF hw hm hr hg hb hε]
    with N hh n m S E d η D K L h f he he' h₁ h₂ hD hf hg' hf'
  have hx : 0 < dt N*(β*U/2) := by rw [he]; unfold dt; positivity
  apply hh n m S E (fun c => allGuards (D c) L) (fun c b => (D c b).indices)
    (fun z c => inaccurate F c (D c) z S L h (dt N*(β*U/2)) η) f he he' h₁ h₂ hf hg'
  · exact fun z c hn => (hD c).pay c hw hx hn
  intro z R hl hp c hn
  exact of_not_not fun hd => hf' R hp c ((hD c).identify e c hl hn hd)

end AH.Census.Group
