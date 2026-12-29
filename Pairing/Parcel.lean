module

public import Pairing.RetainReady

/-! # Joint indexing and restriction of disjoint spatial boxes -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Parcel
open Records Sweep.Panel Filter Topology

variable {X I C B : Type} [AddCommGroup X] {δ : I → X} {A : C → Finset X}
  {n K M L h : ℕ} {t U μ β η : ℝ}

def home (U : Finset X) : U ↪ X := ⟨Subtype.val,Subtype.val_injective⟩

abbrev Lot (A : C → Finset X) := Σ c, ↥(A c)

structure Separate (δ : I → X) (A : C → Finset X) : Prop where
  dis : ∀ c b, c ≠ b → Disjoint (A c) (A b)
  far : ∀ c b, ∀ x ∈ A c, ∀ y ∈ A b, ∀ a : Arc X I,
    touches δ x a → touches δ y a → c = b

def pack (h : Separate δ A) : Lot A ↪ X where
  toFun p := p.2.val
  inj' := by
    rintro ⟨c,x⟩ ⟨b,y⟩ he
    change x.val = y.val at he
    have hm : c = b := of_not_not fun hn =>
      disjoint_left.mp (h.dis c b hn) x.property (he.symm ▸ y.property)
    subst b
    exact congrArg (Sigma.mk c) (Subtype.ext he)

def region (A : C → Finset X) : Lot A → C := Sigma.fst

def localize (h : Separate δ A) (c : C) : Retain (pack h) (home (A c)) (region A)
    (fun _ => ()) c () where
  ix := ⟨fun x => ⟨c,x⟩,fun _ _ he => eq_of_heq (Sigma.mk.inj he).2⟩
  same _ := rfl
  down _ _ := rfl
  up := by
    rintro ⟨b,x⟩ hb
    change b = c at hb
    subst b
    exact ⟨x,rfl,rfl⟩

theorem Separate.packed (h : Separate δ A) : apart (pack h) δ (region A) :=
  fun a j l h₁ h₂ => h.far _ _ _ j.2.property _ l.2.property a h₁ h₂

theorem Separate.restrict (h : Separate δ A) {J : Type} {f : J → C}
    (hi : Function.Injective f) : Separate δ (A ∘ f) where
  dis c b hn := h.dis (f c) (f b) (hi.ne hn)
  far _ _ x hx y hy a h₁ h₂ := hi (h.far _ _ x hx y hy a h₁ h₂)

variable [Fintype C]

omit [AddCommGroup X] in
theorem packed_width (hw : ∀ c, (A c).card ≤ M) : width (region A) M := by
  intro c
  have hp : (univ.filter fun p : Lot A => region A p = c) ⊆
      (univ : Finset (A c)).image (Sigma.mk c) := by
    rintro ⟨b,x⟩ hx
    have hb : b = c := (mem_filter.mp hx).2
    subst b
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  refine (card_le_card hp).trans (card_image_le.trans ?_)
  simpa only [card_univ,Fintype.card_coe] using hw c

end AH.Census.Group.Parcel
