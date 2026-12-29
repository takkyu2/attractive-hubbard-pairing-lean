module

public import Pairing.ReadSwitch

/-! # Reading a full timed word on the output clock -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {T T' : Record X (side n)} {b : Bin n} {S : Finset (Coord n)}
    {K L h i l r : ℕ} {p : Bool} {e : J ↪ X} {j k : J} {x y : X}
    {P : Block X I n}

open Heat.Motion Heat.Motion.Passage
variable [Fintype B] {A : B → Bin n} {w w' : Word B I} {z : Slots A w}
    {z' : Slots A w'} {u : Fin (side n)} {a₀ : B}

/-- Evidence from the final pin values. Vacant bins are allowed, with no
assumption on remote changes elsewhere in the same bin. -/
structure TimedWord (A : B → Bin n) (δ : I → X) (T : Record X (side n))
    (x : X) (w : Word B I) (z : Slots A w) : Prop where
  idle : ∀ b, w b = none → ∀ i p, i < (A b).len →
    T ((A b).stage i) = some (beforeBin A δ x w b,p) → p = true
  move : ∀ b (hb : w b ≠ none), TimedStep T (A b) (beforeBin A δ x w b)
    (beforeBin A δ x w b + direction δ (w b)) (z ⟨b,hb⟩).val

theorem TimedWord.copied [Nonempty J] {a : Dial n X J} {t β : ℝ}
    {V : Finset (Block X I n)}
    (hc : copy a A δ T S t β x w z V) (hr : Ribbon S A L)
    (hv : ∀ q ∈ V, q.valid (finePins I T))
    (ho : ∀ u p, Wire.zIndex n u ∈ S →
      T u = some (Passage.location A δ x w z u,p) → p = true) :
    TimedWord A δ T x w z := by
  constructor
  · intro b hb i p hi hp
    have hh := hr.where_in (i := b) hi
    apply ho _ _ (hr.sub hi)
    rw [spot hr z hh.1 hh.2]
    simpa [hb,direction] using hp
  intro b hb
  obtain ⟨_,hl,hx,hw,g,hg,rfl⟩ := hc
  let j₀ : Steps w := ⟨b,hb⟩
  have hf := ((hg j₀).same (hl.sub _) hx).read_step (hl.sub _)
    (hv _ (mem_image_of_mem g (mem_univ j₀)))
  rw [hg.pre hw j₀,hg.post hw j₀] at hf
  exact hf

end AH.Census.Group
