module

public import Pairing.SocketLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Frame of actual determinant weights with the provisional log extension -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock

variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

variable {C : Type} (L : Frame C)
  {ρ : C → C → ℕ} {q b y ε : ℝ} {D k : ℕ}
  [Fintype σ] [DecidableEq σ]
  (A : Socket L.I L.Y σ) (M : (L.I → Pick L.Y) → L.Paths → Finset L.I → SqR σ)

local notation "Ω₀" => (Socket.allowance ρ (Frame.origin L) q k)

def Frame.measured (L : Frame C) (A : Socket L.I L.Y σ)
    (M : (L.I → Pick L.Y) → L.Paths → Finset L.I → SqR σ) : Frame C :=
  { L with V := Socket.correction A L.W L.g M }

def Frame.entry (l : L.I → Pick L.Y) (f : L.Paths) (S : Finset L.I) :=
  Real.log ((A.links l S).value (M l f S))

structure Prices (L : Frame C) (A : Socket L.I L.Y σ)
    (M : (L.I → Pick L.Y) → L.Paths → Finset L.I → SqR σ)
    (ρ : C → C → ℕ) (D : ℕ) (b y ε : ℝ) : Prop where
  known : Socket.determined M
  first : ∀ (r : L.Perm) w, singly w → Socket.viable L.W (line r w) →
    ∀ (f : L.Paths) i S, i ∉ S → Background.inside L.g L.W (line r w) f (insert i S) →
      |Roll.change (L.entry A M (line r w) f) i S -
        Roll.change (Socket.price L.W L.g (line r w) f) i S| ≤ ε
  both : ∀ (r : L.Perm) w, singly w → Socket.viable L.W (line r w) →
    ∀ (f : L.Paths) i j S, i ≠ j → i ∉ S → j ∉ S → D < ρ (L.origin i) (L.origin j) →
      Background.inside L.g L.W (line r w) f (insert i (insert j S)) →
      let H := L.entry A M (line r w) f
      |H (insert i (insert j S)) - H (insert i S) - H (insert j S) + H S| ≤
        1/y^800/b^(ρ (L.origin i) (L.origin j) - D)

variable {L A M}

theorem Prices.changes (h : Prices L A M ρ D b y ε) (ha : A.Distinct)
    (hr : Veil.Measure ρ) (hg : Socket.incidentRange L.g ρ L.origin D)
    (hb : Socket.Margin q b y ε D k) :
    (L.measured A M).Changes Ω₀ where
  localV := Socket.local_correction A L.W L.g M h.known
  costs r w hw hh f T ht := by
    refine Socket.costs ha hw hr hg hb ?_ ?_
    · intro i hi S hs he
      exact h.first r w hw hh f i S he (ht.sub (insert_subset hi hs))
    intro i hi j hj S hs hn hx hz hd
    exact h.both r w hw hh f i j S hn hx hz hd (ht.sub (insert_subset hi (insert_subset hj hs)))

end AH.Fibre.Lane
