module

public import Pairing.Catalog

/-! # Counting moving blocks and their clock area directly on a scan -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records Sweep Wick.Clock Sweep.Panel

variable {n : ℕ} {X I J C B : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {e : J ↪ X} {δ : I → X} {F : J → C} {c : C} {S : Finset (Coord n)}
  {T : Record X (side n)} {b : Bin n} {D : B → Bin n} {j k : J}
  {l r l' r' K L h : ℕ} {t U μ β η : ℝ}
local notation "ℕ₀" => side n
local notation "Φ" => projected e S T
local notation "Φ₀" => finePins I T
local notation "Λ" => lines δ t U μ β T

open Wick.Clock.ArrayCore

variable [Fintype B] (g : Scan e δ F c S D T K L h)
local notation "𝒜" => display e I F c S D T L
local notation "𝒟" => Deck e I F c S D T L
local notation "ΠD" => pieces Λ 𝒜

include g

theorem Scan.move_count :
    (univ.filter fun z => (ΠD z).charged).card ≤ K := by
  let Z := univ.filter fun z => (ΠD z).charged
  let V := moving F c D Φ
  have hh (z : ↥Z) : ∃ i : ↥V, ∃ s d, 𝒜 z.val = .move s d ∧
      Tagged e F c S T (D i.val) false s ∧ Tagged e F c S T (D i.val) true d := by
    obtain ⟨s,d,he⟩ := Panel.moving (mem_filter.mp z.property).2
    have hz : availableBlock e F c S D T L (𝒜 z.val) := z.val.property
    rw [he] at hz
    obtain ⟨i,ha,hb⟩ := hz
    exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,ha.changes⟩⟩,s,d,he,ha,hb⟩
  choose f hf using hh
  have hi : Function.Injective f := by
    intro z w he
    obtain ⟨s,d,hz,ha,hb⟩ := hf z
    obtain ⟨s',d',hw,ha',hb'⟩ := hf w
    rw [he] at ha hb
    exact Subtype.ext (Subtype.ext (hz.trans ((g.alone ha hb ha' hb').trans hw.symm)))
  have hn : Z.card ≤ V.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi
  exact hn.trans g.read.count

theorem Scan.tile_size (z : 𝒟) : (foot I T (𝒜 z)).card ≤ 4*L := by
  rcases z with ⟨z,hz⟩
  change (foot I T z).card ≤ 4*L
  cases z with
  | quiet s p =>
    rw [quiet_foot]
    exact card_image_le.trans hz.2.2.2
  | move s d =>
    obtain ⟨i,ha,hb⟩ := hz
    have h₁ := (ha.small (g.layout.sub i) (g.read.pins i)).2
    have h₂ := (hb.small (g.layout.sub i) (g.read.pins i)).2
    rw [move_foot,quiet_foot,quiet_foot]
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add (card_image_le.trans h₁) (card_image_le.trans h₂)).trans (by omega)

omit g [Fintype B] [AddCommGroup X] in
theorem allowed.support {s : Strip X I (side n)} (ha : allowed e F c S T L s)
    (p : Bool) (v : Fin (side n) × X) (hv : v ∈ foot I T (.quiet s p)) :
    Wire.zIndex n v.1 ∈ S ∧ ∃ j, F j = c ∧ e j = v.2 := by
  rw [quiet_foot] at hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  exact ⟨ha.2.1 _ hu,ha.1⟩

theorem Scan.support (z : 𝒟) (v : Fin (side n) × X) (hv : v ∈ foot I T (𝒜 z)) :
    Wire.zIndex n v.1 ∈ S ∧ ∃ j, F j = c ∧ e j = v.2 := by
  rcases z with ⟨z,hz⟩
  change v ∈ foot I T z at hv
  cases z with
  | quiet s p => exact allowed.support hz.2 p v hv
  | move s d =>
    obtain ⟨i,ha,hb⟩ := hz
    rw [move_foot,mem_union] at hv
    rcases hv with hv|hv
    · exact (ha.small (g.layout.sub i) (g.read.pins i)).1.support false v hv
    exact (hb.small (g.layout.sub i) (g.read.pins i)).1.support true v hv

theorem Scan.volume [Fintype J] {M : ℕ} (hw : Group.width F M) :
    (spread I T 𝒜 univ).card ≤ M*S.card := by
  let W := univ.filter fun j => F j = c
  let f := fun v : Fin (side n) × X => (v.2,Wire.zIndex n v.1)
  have hi : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨v,y⟩ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Prod.ext ((Wire.zIndex n).injective h₂) h₁
  have hs : (spread I T 𝒜 univ).image f ⊆ W.image e ×ˢ S := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hv
    obtain ⟨hm,j,hj,he⟩ := g.support z v hz
    exact mem_product.mpr ⟨mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,he⟩,hm⟩
  have hh := card_le_card hs
  rw [card_image_of_injective _ hi,card_product,card_image_of_injective _ e.injective] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (hw c))

end AH.Census.Group
