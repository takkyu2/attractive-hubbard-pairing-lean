module

public import Pairing.WipeSignal

/-! # A wiped row cannot be adjacent to a variation of the remaining background -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion.Passage
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

variable {X I B C : Type} [AddCommGroup X] [Fintype B] [Fintype C]
    {δ : I → X} {x y x' y' : X} {p : Bool → X} {s s' : Option Bool}
    {F : B → X → Bool → Prop} {F' : C → X → Bool → Prop}
    {d : B → ℕ} {d' : C → ℕ} {v v' : Trip X B C I}
    {b : B} {k l : ℕ} {w w' : Word B I}
local notation "𝐗" => (site δ d x w)

def ShadowFree (δ : I → X) (d : B → ℕ) (G : B → X → Bool → Prop) (x : X) (w : Word B I) :=
  (∀ b, ∀ k ∈ ({d b,d b+1} : Finset ℕ), ∀ p, ¬G b (site δ d x w k) p) ∧
  (∀ b, w b ≠ none → ∀ k ∈ ({d b,d b+1} : Finset ℕ), ∀ y,
    Photo.adjacent δ (site δ d x w k) y → ¬varies (G b) y)

theorem BinPath.shadow {G : B → X → Bool → Prop}
    (h : BinPath δ d F x w) (hs : Simple δ) (hd : Injective d)
    (hv : ∀ b y, varies (G b) y → varies (F b) y)
    (ho : ∀ b, ∀ k ∈ ({d b,d b+1} : Finset ℕ), ∀ p, ¬G b (𝐗 k) p) :
    ShadowFree δ d G x w := by
  refine ⟨ho,fun b hb k hk y hy hn => ?_⟩
  have he := (h b).guard (site_changes hs hd hb) _ (site_pair hk) y hy (hv b y hn)
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact hn (iff_of_false (ho b (d b) (by simp) false) (ho b (d b) (by simp) true))
  exact hn (iff_of_false (ho b (d b+1) (by simp) false) (ho b (d b+1) (by simp) true))

end AH.Census.Group.Heat.Motion.Passage
