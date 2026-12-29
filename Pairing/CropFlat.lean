module

public import Pairing.RideOrder

/-! # Trimming constant portions of a linked segment -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace ArrayCore Relation


variable {X σ : Type} {r : σ → σ → Prop} {x y : σ → X}
  {i j k : σ} {f : σ → ℕ} {S Z : Finset X}

namespace Segment

local notation "p" => ReflTransGen r
variable (h : ∀ a b, r a b → y a = x b) (hf : ∀ a b, r a b → f a < f b)

include hf in
theorem order (u : p i j) : i = j ∨ f i < f j := by
  induction u with
  | refl => exact .inl rfl
  | @tail b c _ he ih =>
    exact .inr (ih.elim (fun e => e.symm ▸ hf b c he) (fun e => e.trans (hf b c he)))

include hf in
theorem mono (u : p i j) : f i ≤ f j :=
  (order hf u).elim (fun e => (congrArg f e).le) le_of_lt

include h in
theorem flat (u : p i j) (h₀ : ∀ a, p i a → p a j → x a = y a) : x i = y j := by
  induction u with
  | refl => exact h₀ i .refl .refl
  | @tail b c hab he ih =>
    exact (ih fun a ha hb => h₀ a ha (hb.tail he)).trans
      ((h b c he).trans (h₀ c (hab.tail he) .refl))

include h hf

theorem flat_before (u : p i j) (h₀ : ∀ a, p i a → p a j → a ≠ j → x a = y a) : x i = x j := by
  rcases u.cases_tail with e|⟨b,hb,he⟩
  · rw [e]
  exact (flat h hb fun a ha ha' => h₀ a ha (ha'.tail he)
    (fun e => ((mono hf ha').trans_lt (hf b j he)).ne (congrArg f e))).trans (h b j he)

theorem flat_after (u : p i j) (h₀ : ∀ a, p i a → p a j → a ≠ i → x a = y a) : y i = y j := by
  rcases u.cases_head with e|⟨b,he,hb⟩
  · rw [e]
  exact (h i b he).trans (flat h hb fun a ha ha' => h₀ a (.head he ha) ha'
    (fun e => ((hf i b he).trans_le (mono hf ha)).ne (congrArg f e.symm)))

end Segment
end AH.Wick.Clock
