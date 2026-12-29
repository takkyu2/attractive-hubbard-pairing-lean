module

public import Pairing.SelectStage

/-! # Stable local witnesses on a common erased record -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

open Table.Recorder
variable {T T' : Record X (side n)} {mode : Option Bool} {G G' : Finset X}
    {H₀ : Header X n m} {U₀ : RawKey X n}
    {test : X → X → Option Bool → Route X I A A' → Prop}
    {probe : Record X (side n) → X → Prop} {T₀ : Record X (side n)}
    {front : Option Bool → Record X (side n) → Header X n m}
variable {judge : Header X n m → X → X → Option Bool → Route X I A A' → Prop}
local notation "𝘫" => (selectRaw A A' δ p (Prod.fst H₀) (judge H₀))

def sieveTest (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (p : Bool → X)
    (front : Option Bool → Record X (side n) → Header X n m)
    (judge : Header X n m → X → X → Option Bool → Route X I A A' → Prop)
    (probe : Record X (side n) → X → Prop) (h : Header X n m)
    (mode : Option Bool) (T : Record X (side n)) (G : Finset X) (x : X) :=
  let read := selectRaw A A' δ p h.1 (judge h) G
  ∃ T', front none T' = h ∧ read none T' = read mode T ∧ probe T' x

abbrev SieveKey (X : Type) (n m : ℕ) := Header X n m × Finset X × RawKey X n

def sieveKey (A : B → Bin n) (A' : C → Bin n) (δ : I → X) (p : Bool → X)
    (front : Option Bool → Record X (side n) → Header X n m)
    (judge : Header X n m → X → X → Option Bool → Route X I A A' → Prop)
    (probe : Record X (side n) → X → Prop)
    (mode : Option Bool) (T : Record X (side n)) : SieveKey X n m :=
  let h := front mode T
  let G := settled (sieveTest A A' δ p front judge probe h mode T)
  (h,G,selectRaw A A' δ p h.1 (judge h) G mode T)

local notation "𝘴" => (sieveTest A A' δ p front judge probe H₀)

local notation "𝘵" => (settled (𝘴 mode T))

local notation "𝘷" => (sieveKey A A' δ p front judge probe)

theorem sieveKey.read (he : 𝘷 mode T = (H₀,G,U₀)) :
    front mode T = H₀ ∧ 𝘵 = G ∧ 𝘫 G mode T = U₀ := by
  have hh : front mode T = H₀ := congrArg Prod.fst he
  simp only [sieveKey,hh,Prod.mk.injEq,true_and] at he
  exact ⟨hh,he.1,by rw [← he.1]; exact he.2⟩

theorem sieveKey.witness (he : 𝘷 mode T = (H₀,G,U₀)) (hx : x ∈ G) :
    ∃ T', front none T' = H₀ ∧ 𝘫 G none T' = U₀ ∧ probe T' x := by
  obtain ⟨_,h₁,h₂⟩ := sieveKey.read he
  rw [← h₂,← h₁]
  exact settled.local_test (h₁.symm ▸ hx : x ∈ 𝘵)

theorem sieveKey.admitted (he : 𝘷 none T = (H₀,G,U₀)) (hp : probe T x) : x ∈ G := by
  obtain ⟨hh,h₁,_⟩ := sieveKey.read he
  rw [← h₁]
  exact settled.retains (P := 𝘴 none T) fun _ => ⟨T,hh,rfl,hp⟩

theorem sieveKey.same (he : 𝘷 none T = (H₀,G,U₀))
    (hh : front mode T' = H₀) (hs : ∀ G', G ⊆ G' → 𝘫 G' none T = 𝘫 G' mode T') :
    𝘷 mode T' = (H₀,G,U₀) := by
  obtain ⟨_,h₁,h₂⟩ := sieveKey.read he
  have h₃ : settled (𝘴 none T) = settled (𝘴 mode T') := by
    apply settled.same
    intro W hw
    rw [h₁] at hw
    funext x
    simp only [sieveTest,hs W hw]
  simp only [sieveKey,hh,← h₃,h₁,← hs G (Subset.refl _),h₂]

end Passage
end AH.Census.Group.Heat.Motion
