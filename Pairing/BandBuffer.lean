module

public import Pairing.ColumnSet
public import Pairing.PinAge

/-! # A deterministic buffer criterion for the displayed physical patch -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {B : Type} [Fintype B] {D : B → Bin n} {S : Finset (Coord n)}
  {L : ℕ} {i k : B} {l r : ℕ} {v u w : Fin (side n)}

variable {X J C : Type} {e : J ↪ X} {F : J → C} {c : C} {T : Record X (side n)}
  {j : J} {p q : Bool}
local notation "Φ" => projected e S T

variable {I : Type} [Fintype X] [Fintype I] [AddCommGroup X] {δ : I → X}
  {K h : ℕ} {t U μ β : ℝ}
local notation "Λ" => lines δ t U μ β T
local notation "ℛ" => finePins I T
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
open Wick.Clock.ArrayCore

variable {T' : Record X (side n)} {χ : Node X I (side n) → ℝ} {m : ℕ}
  {s d : Strip X I (side n)}
local notation "Λ₂" => lines δ t U μ β T'
local notation "ℛ₂" => finePins I T'
local notation "𝒜₂" => display e I F c S D T' L

variable {Z₀ : Finset X} {a b' : Fin (side n)} {K' : ℕ} {ν η : ℝ}
local notation "Y" => dilate t U
local notation "d₀" => Fintype.card I


def padding (e : J ↪ X) (δ : I → X) (F : J → C) (c : C) (Z₀ : Finset X) (m : ℕ) :=
  ∀ x ∈ Z₀, ∃ f : X → ℕ, (∀ u v, neighbors δ u v → f u ≤ f v+1) ∧
    f x = 0 ∧ ∀ y, f y ≤ m+1 → ∃ j, e j = y ∧ Group.interior e δ F c j

def guardsTime (D : B → Bin n) (L m : ℕ) (a b : Fin (side n)) :=
  ∃ i k, (D i).stop + reserve L m ≤ a.val ∧ b.val + reserve L m ≤ (D k).first

def zone (I : Type) [Fintype I] (Z₀ : Finset X) (a b : Fin (side n)) :
    Node X I (side n) → ℝ :=
  mask Z₀ (pinSlot X I a).val (pinSlot X I b).val

theorem Ribbon.surrounds (r : Ribbon S D L) (g : Scan e δ F c S D T K L h)
    (hj : F j = c) (ht : (occupiedSteps T).card ≤ L)
    (hd : guardsTime D L m a b')
    {v z : Node X I (side n)} {f : X → ℕ}
    (ha : pinSlot X I a ≤ z.1) (hb : z.1 ≤ pinSlot X I b')
    (he : radius I T L f z v ≤ m+1) : bracket I S T (e j) v.1 := by
  obtain ⟨i,k,h₁,h₂⟩ := hd
  obtain ⟨l,p,_,_,hp⟩ := g.read.pins i j hj 0 (by simpa using r.long i)
  obtain ⟨u,q,_,_,hq⟩ := g.read.pins k j hj 0 (by simpa using r.long k)
  refine ⟨_,_,p,q,r.sub hp.1,r.sub hq.1,
    (projected_mark (r.fill.1.sub i) hp.1).mp hp,
    (projected_mark (r.fill.1.sub k) hq.1).mp hq,?_⟩
  exact buffered_time ht ((Nat.add_le_add_right (r.where_in hp.1).2.le _).trans h₁)
    (h₂.trans (r.where_in hq.1).1) ha hb he

theorem Ribbon.covered (r : Ribbon S D L) (g : Scan e δ F c S D T K L h)
    (hj : coherent F c D Φ L) (ht : (occupiedSteps T).card ≤ L)
    (hq : padding e δ F c Z₀ m) (hd : guardsTime D L m a b') :
    deep δ T (origin Λ 𝒜) (position Λ 𝒜) L m (zone I Z₀ a b') := by
  intro z hz
  have hz' : z.2 ∈ Z₀ ∧ pinSlot X I a < z.1 ∧ z.1 ≤ pinSlot X I b' := by
    unfold zone mask at hz
    split at hz
    · rename_i h₀; exact h₀
    exact (one_ne_zero hz).elim
  obtain ⟨f,hf,hz₀,hf'⟩ := hq z.2 hz'.1
  refine ⟨f,hf,hz₀,?_⟩
  rintro ⟨w,y⟩ he
  obtain ⟨j,rfl,hj'⟩ := hf' y (max_le_iff.mp he).1
  exact r.both g hj hj' (r.surrounds g hj'.1 ht hd hz'.2.1.le hz'.2.2 he)

omit [Fintype B] in
theorem flip_in_zone (g : sameClock T T')
    (h : ∀ i x p, T i = some (x,p) → T' i ≠ some (x,p) → x ∈ Z₀ ∧ a < i ∧ i ≤ b') :
    changesIn I T T' (zone I Z₀ a b') ∧ changesIn I T' T (zone I Z₀ a b') := by
  suffices hh : changesIn I T T' (zone I Z₀ a b') from ⟨hh,hh.swap g⟩
  intro i x p hp hn
  obtain ⟨hx,h₁,h₂⟩ := h _ _ _ hp hn
  exact ite_eq_left ⟨hx,pins_strict X I h₁,(pins_strict X I).monotone h₂⟩

end AH.Census.Group
