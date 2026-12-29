module

public import Pairing.RideIdle
public import Pairing.RecordSignal

/-! # Observable charged marks and their actual local occupancy cap -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records Sweep Spectral Sweep.Beacon Sweep.Panel Heat Heat.Motion Excess Wick.Clock

variable {n l : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    [Fintype B] [Nonempty J] [Fintype J]
    {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
    {D : B → Bin n} {K L h M : ℕ} {t U μ β η ν H D₀ R : ℝ}
    {α₁ α₂ : B} {a₁ a₂ : Fin (side n)} {z₁ z₂ : Fin l → Fin (side n)}
    {m' l' k' a Z₁ : ℕ} {b' : ℝ} {i : I} {G : Spectral.Grid δ (side l')}
    {Z Z' : Finset (Label m' X)}
    {r ε θ A : ℝ} {p : Fin l → X → ℝ} {u : ℕ}
variable {V W P Q : Type} [Fintype V] [Fintype W] [Fintype P] [Fintype Q]
    (w : Heat.Windows V W P Q B) {σ q γ : ℝ}
    {T : Record X (side n)} {E E' : Finset (Record X (side n))}
    {φ : X → Record X (side n) → ℝ}
    {f : X → Word V I → Word W I → ℝ}
variable {m : ℕ} [NeZero m] {Y₁ : Finset X} {T₁ : ℝ}

variable {Y₂ : Finset X} {z₀ : Fin (side n)}
local notation "𝓚" => confined e I F c S D L a₁ a₂ z₀ Y₂
local notation "ℛ" => readWord e δ F c S D T L a₁ a₂ z₀

def charges (e : J ↪ X) (δ : I → X) (F : J → C) (c : C)
    (S : Finset (Coord n)) (D : B → Bin n) (L : ℕ) (a₁ a₂ z₀ : Fin (side n))
    (Y : Finset X) (f : X → Word V I → Word W I → ℝ) (x : X) (T : Record X (side n)) : ℝ :=
  let s := readWord e δ F c S D T L a₁ a₂ z₀ x
  if confined e I F c S D L a₁ a₂ z₀ Y x T then f x (s ∘ w.first) (s ∘ w.second) else 0

def capped (G : Spectral.Grid δ (side l')) (Y : Finset X) (z : Fin (side n))
    (m : ℕ) (A : ℝ) (T : Record X (side n)) :=
  ∀ x, ((Y.filter fun y => Swarm.Covers G m x y ∧ onSpan (finePins I T) (pinSlot X I z) y).card : ℝ) ≤ A

local notation "φ₀" => charges w e δ F c S D L a₁ a₂ z₀ Y₂ f

omit [Fintype J] [Nonempty J] [Fintype B] [Fintype V] [Fintype W] [Fintype P] [Fintype Q] in
theorem charged {x : X} (h : φ₀ x T ≠ 0) : 𝓚 x T := by
  by_contra hn
  exact h (ite_eq_right hn)

omit [Fintype J] [Nonempty J] [Fintype B] [Fintype V] [Fintype W] [Fintype P] [Fintype Q] [NeZero m] in
theorem capped.active {o : Fin l ↪ X} (h : ∀ T ∈ E, capped G Y₁ z₀ m A T)
    (ho : ∀ j, o j ∈ Y₁) (hv : Excess.live E φ₀ o) :
    localCap G o m A := by
  obtain ⟨T,ht,hv⟩ := hv
  intro x
  apply le_trans _ (h T ht x)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn o _ o.injective.injOn
  intro j hj
  exact mem_filter.mpr ⟨ho j,(mem_filter.mp hj).2,(charged w (hv j)).1⟩

end AH.Census.Group
