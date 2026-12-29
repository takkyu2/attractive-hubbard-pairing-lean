module

public import Pairing.ProbeException
public import Pairing.GroupBad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform tail for exceptions to a two-hop description on separated regions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Census.Group
open Records

variable {J X I C B : Type} [Fintype C] [Fintype J] [Fintype X] [AddCommGroup X] [Fintype I]
  [Fintype B] [Nonempty B] (e : J ↪ X) (i : I) (δ : I → X) (F : J → C)
  {n : ℕ} (S : Finset (Coord n)) (A : C → Finset (Coord n)) (D : C → B → Finset (Coord n))

def abnormal (a r : ℝ) (R : Tape n J) : ℝ :=
  if ∀ z, legal e δ S z R → ∀ c, fails F c S (A c) (D c) z a r then 1 else 0

variable {δ F} {t U μ β ε r : ℝ} {M : ℕ}

theorem abnormal_bound (hs : Simple δ) (ht : 0 < t) (hU : 0 < U) (hcold : 2*t ≤ U)
    (hμ : μ ≤ -U/2) (hβ : 0 < β) (hF : apart e δ F) (hw : width F M) (hm : 0 < M)
    (hr : 4 ≤ r) (hg : r ≤ premium t U (Fintype.card I) M)
    (hb : (Fintype.card B:ℝ) ≤ r) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n m : ℕ) (S : Finset (Coord n)) (E : ℝ)
      (A : C → Finset (Coord n)) (D : C → B → Finset (Coord n)),
      N = side n → side n = m+m → duration S (β*scale t U) ≤ E →
      (∀ c b, 4 * duration S (β*scale t U) + r^2 * duration (S ∩ A c) (β*scale t U) +
        r * duration (S ∩ D c b) (β*scale t U) ≤ E) →
      sample e S δ t U μ β i (abnormal e δ F S A D (β*U/2) r) ≤
        (2*Z δ t U μ β) * ((r⁻¹)^Fintype.card C * ceilingCost S E (Fintype.card I) M J) + ε := by
  filter_upwards [exceptions (B := B) e i hs ht hU hcold hμ hβ hF hw hm hε]
    with N h n m S E A D hn heq hd hp
  apply h n m S r E _ (fun c b => peak (A c) (D c b) r) hn heq (by linarith)
  · intro R; unfold abnormal; split <;> simp
  · intro R; unfold abnormal; split <;> simp
  · exact fun c b i => lt_of_lt_of_le (by norm_num) (peak_lb _ _ hr i)
  · exact hd
  · exact fun c b => (peak_power _ _ _ (by unfold scale; positivity) hr).trans (hp c b)
  intro z R hl hf c
  unfold abnormal at hf
  split at hf
  · rename_i h
    exact failure_score F c S (A c) (D c) z (by positivity) hr hg hb (h z hl c)
  exact (lt_irrefl _ hf).elim

end AH.Census.Group
