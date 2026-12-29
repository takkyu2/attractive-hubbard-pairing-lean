module

public import Pairing.BinCover
public import Pairing.Deficient

/-! # Short gaps around changes and frequent observations on the long scale -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {J C X I : Type} (F : J → C) (c : C) (b : Bin n) (R : Tape n J)

def frequent (L : ℕ) :=
  ∀ j, F j = c → ∀ k, k+2*L ≤ b.len →
    ∃ l p, k ≤ l ∧ l < k+2*L ∧ b.marks R j l p

variable [Fintype J] {T : Finset (Finset (Coord n))} {L h : ℕ}
  {z : State J n} {S : Finset (Coord n)}

theorem often (hl : 0 < L) (ht : b.blocks L ⊆ T)
    (hm : ¬missing F c T (recordOf F R c)) : frequent F c b R L := by
  intro j hj k hk
  obtain ⟨t,h₀,h₁⟩ := b.cover L hl hk
  by_contra hp
  apply hm
  refine ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,t,ht h₀,?_⟩
  intro i hi he
  obtain ⟨p,hp'⟩ := (present_iff _ _).mp he
  obtain ⟨l,h₂,h₃,rfl⟩ := h₁ i hi
  exact hp ⟨l,p,h₂,h₃,h₃.trans_le hk,(select_spec F c hj).mp hp'⟩

theorem spaced (he : h+1 ≤ L) (hf : frequent F c b R L)
    (hn : ¬premature F c S (future h) z (recordOf F R c))
    {k : ℕ} (hk : k < b.len) (hp : b.slot k ∈ changes F c S z)
    (hg : b.slot k ∉ b.guards L) : room F c b R k h := by
  obtain ⟨h₀,h₁⟩ := b.middle L hk hg
  intro j hj
  obtain ⟨l,p,_,hl,hl'⟩ := hf j hj 0 (by omega)
  obtain ⟨r,q,hr,_,hr'⟩ := hf j hj (b.len-2*L) (by omega)
  refine ⟨⟨l,p,hl',by omega⟩,⟨r,q,hr',by omega⟩,?_⟩
  intro i v hi
  by_contra! ha
  exact hn ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,b.slot i,
    mem_biUnion.mpr ⟨_,hp,b.near_slot ha.1 ha.2⟩,
    (present_iff _ _).mpr ⟨v,(select_spec F c hj).mpr hi.2⟩⟩

variable [AddCommGroup X] {e : J ↪ X} {δ : I → X} {R}

theorem recognizes (hl : legal e δ S z R) (hs : b.indices ⊆ S)
    (he : h+1 ≤ L) (hf : frequent F c b R L)
    (hn : ¬premature F c S (future h) z (recordOf F R c))
    (hg : ∀ i ∈ changes F c S z, i ∉ b.guards L)
    (hc : (changes F c S z ∩ b.indices).card < 4) :
    regularBin e δ F c b R h := by
  let W (i : Coord n) := ∀ k, k < b.len → b.slot k = i → room F c b R k h
  have hw : ∀ i ∈ changes F c S z ∩ b.indices, W i := by
    intro i hi k hk heq
    subst i
    exact spaced F c b R he hf hn hk (mem_inter.mp hi).1 (hg _ (mem_inter.mp hi).1)
  rcases decode F c b hl hs hc hw with hh|⟨k,a,u,v,hw',hp⟩
  · exact .inl hh
  exact .inr ⟨k,a,u,v,hw' k hp.mem rfl,hp⟩

end AH.Census.Group
