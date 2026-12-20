import FiniteSlotColumnMap

/-!
# Comparison of two nested images
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Assembly
open ThinArray.Slit (Included into imageDomain)

variable {V W Z : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  {A : Complex V} {B : Complex W} {C : Complex Z} {p n : ℕ}

lemma from_image_cycles (f : ChainMap A B) (h : Function.Injective f.f)
    {z : W} (e : z ∈ (imageDomain f).C.cycles n) :
    ∃ x ∈ A.cycles n, f.f x = z := by
  obtain ⟨⟨x,hx,rfl⟩,he⟩ := e
  refine ⟨x,⟨hx,h ?_⟩,rfl⟩
  rw [← f.commute _ _ hx,map_zero]
  exact he

lemma from_image_bounds (f : ChainMap A B) (h : Function.Injective f.f)
    {z : V} (e : f.f z ∈ (imageDomain f).C.bounds n) : z ∈ A.bounds n := by
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := e
  exact ⟨x,hx,h ((f.commute _ _ hx).symm.trans he)⟩

lemma into_image_bounds (f : ChainMap A B) {z : V} (e : z ∈ A.bounds n) :
    f.f z ∈ (imageDomain f).C.bounds n := by
  obtain ⟨x,hx,rfl⟩ := e
  exact ⟨f.f x,⟨x,hx,rfl⟩,f.commute _ _ hx⟩

theorem Computes.image (f : ChainMap A B) (g : ChainMap B C) (k : ChainMap A C)
    (eg : Function.Injective g.f) (ek : Function.Injective k.f)
    (e : ∀ x, k.f x = g.f (f.f x)) (h : ∀ n ≤ p, Function.Bijective (f.map n)) :
    Computes (imageDomain k) (imageDomain g) p := by
  have t : Included (imageDomain k) (imageDomain g) := by
    rintro n _ ⟨x,hx,rfl⟩
    exact ⟨f.f x,f.grade n x hx,(e x).symm⟩
  refine ⟨t,?_⟩
  intro n hn
  constructor
  · apply ((into t).map_injective_iff _).mpr
    intro z hz he
    obtain ⟨x,hx,rfl⟩ := from_image_cycles k ek hz
    change k.f x ∈ (imageDomain g).C.bounds n at he
    rw [e] at he
    exact into_image_bounds k ((f.map_injective_iff _).mp (h _ hn).1 x hx
      (from_image_bounds g eg he))
  apply ((into t).map_surjective_iff _).mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := from_image_cycles g eg hz
  obtain ⟨y,hy,hb⟩ := (f.map_surjective_iff _).mp (h _ hn).2 x hx
  refine ⟨k.f y,⟨⟨y,hy.1,rfl⟩,(k.onCycles _ hy).2⟩,?_⟩
  change k.f y - g.f x ∈ _
  rw [e,← map_sub]
  exact into_image_bounds g hb

end HaefligerThurston.FiniteSlot
