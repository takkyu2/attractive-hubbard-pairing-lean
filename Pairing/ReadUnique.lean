module

public import Pairing.ReadSteps
public import Pairing.RideJunction

/-! # Uniqueness along a single locally regular route, including its jump times -/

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

/-- The possible destination and the window time of a step are read locally. -/
def Decodes (δ : I → X) (T : Record X (side n)) (b : Bin n) (x : X) :=
  ∀ y y' i i', nextTo δ x y → nextTo δ x y' →
    TimedStep T b x y i → TimedStep T b x y' i' → y = y' ∧ i = i'

omit [Fintype I] [Fintype X] in
theorem Decodes.of_regular {W : Finset X}
    (hs : b.indices ⊆ S) (hx : innerSite δ W x)
    (hh : regularBin (Parcel.home W) δ (fun _ => ()) () b
      (projected (Parcel.home W) S T) h) : Decodes δ T b x := by
  intro y y' i i' hy hy' hi hi'
  obtain ⟨a,c,d,f,hx₀,hy₀,rfl⟩ := hi
  obtain ⟨a',c',d',f',hx₁,hy₁,rfl⟩ := hi'
  have h₀ := hh.unambiguous (j := ⟨x,hx.1⟩) (i := ⟨x,hx.1⟩) rfl rfl
    (hx₀.read (e := Parcel.home W) (j := ⟨x,hx.1⟩) hs rfl) (hx₁.read (e := Parcel.home W) (j := ⟨x,hx.1⟩) hs rfl)
  have h₁ := hh.unambiguous (j := ⟨y,hx.2 _ hy⟩) (i := ⟨y',hx.2 _ hy'⟩) rfl rfl
    (hy₀.read (e := Parcel.home W) (j := ⟨y,hx.2 _ hy⟩) hs rfl) (hy₁.read (e := Parcel.home W) (j := ⟨y',hx.2 _ hy'⟩) hs rfl)
  exact ⟨congrArg Subtype.val h₁.1,congrArg₂ max h₀.2.1 h₁.2.1⟩

local notation "P₀" => (beforeBin A δ x w)
local notation "P₁" => (beforeBin A δ x w')

omit [Fintype I] [Fintype X]

theorem TimedWord.still (hh : TimedWord A δ T x w z) (hg : TimedWord A δ T x w' z')
    (he : P₀ a₀ = P₁ a₀) (hn : w a₀ = none) : w' a₀ = none := by
  by_contra hne
  obtain ⟨_,_,_,_,hf,_⟩ := hg.move _ hne
  obtain ⟨hi,hp⟩ := hf.last
  rw [← he] at hp
  exact Bool.false_ne_true (hh.idle _ hn _ _ hi hp)

theorem TimedWord.neighbor (_hh : TimedWord A δ T x w z) (hn : w a₀ ≠ none) :
    nextTo δ (P₀ a₀) (P₀ a₀ + direction δ (w a₀)) := by
  cases he : w a₀ with
  | none => exact (hn he).elim
  | some d =>
    change nextTo δ (P₀ a₀) (near δ (P₀ a₀) d)
    by_contra h
    have hp := Field.bond_dir δ (P₀ a₀) d
    rw [Field.bond,ite_eq_right h] at hp
    exact zero_ne_one hp

theorem TimedWord.unique (hh : TimedWord A δ T x w z) (hg : TimedWord A δ T x w' z')
    (hs : Simple δ) (hd : ∀ b, w b ≠ none → Decodes δ T (A b) (P₀ b)) :
    w = w' ∧ HEq z z' := by
  have eq (k : ℕ) : ∀ b, (A b).first < k → w b = w' b := by
    induction k with
    | zero => intro b hb; omega
    | succ k ih =>
      intro b hb
      have hx : P₀ b = P₁ b := by
        refine congrArg (x + ·) (sum_congr rfl fun j _ => ?_)
        by_cases hj : (A j).first < (A b).first
        · rw [ih j (by omega)]
        rw [ite_eq_right hj,ite_eq_right hj]
      by_cases h : w b = none
      · exact h.trans (hh.still hg hx h).symm
      have h' : w' b ≠ none := fun hf => h (hg.still hh hx.symm hf)
      have ha := hg.move _ h'
      have hn := hg.neighbor h'
      rw [← hx] at ha hn
      have hv := (hd b h _ _ _ _ (hh.neighbor h) hn (hh.move b h) ha).1
      obtain ⟨d,ha'⟩ := Option.ne_none_iff_exists'.mp h
      obtain ⟨d',hb'⟩ := Option.ne_none_iff_exists'.mp h'
      rw [ha',hb'] at hv ⊢
      exact congrArg some (hs.unique δ (P₀ b) (a₁ := d) (a₂ := d') hv)
  have he := funext fun b => eq _ b (Nat.lt_succ_self _)
  subst w'
  refine ⟨rfl,heq_of_eq (funext fun l₀ => Fin.ext ?_)⟩
  exact (hd _ l₀.property _ _ _ _ (hh.neighbor l₀.property) (hg.neighbor l₀.property)
    (hh.move _ l₀.property) (hg.move _ l₀.property)).2

end AH.Census.Group
