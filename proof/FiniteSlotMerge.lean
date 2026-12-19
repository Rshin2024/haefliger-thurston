import FiniteSlotMayer

/-!
# The sum and the intersection with a common subcomplex
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Computes
open Assembly
open ThinArray.Slit (Included into)

variable {V : Type} [AddCommGroup V] {X : Complex V}
  {R S A B C : Domain X} {n p : ℕ} {z : V}

theorem merge (ha : Computes R A p) (hb : Computes R B p) (hc : Computes R C p)
    (inter : ∀ j, A.fit j ⊓ B.fit j = C.fit j)
    (bottom : ∀ v ∈ X.chain 0, X.d v = 0) :
    Computes R (merger A B) p := by
  have ca : Included C A := fun j => by rw [← inter];exact inf_le_left
  have cb : Included C B := fun j => by rw [← inter];exact inf_le_right
  have ca' := hc.inherited ha ca
  let e : Included R (merger A B) := fun n => (ha.inside n).trans le_sup_left
  refine ⟨e,?_⟩
  intro n hn
  constructor
  · apply ((into e).map_injective_iff n).mpr
    rintro z hz ⟨v,hv,he⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp
      (show v ∈ A.fit (n+1) ⊔ B.fit (n+1) from hv)
    change X.d (x+y) = z at he
    rw [map_add] at he
    have hd : X.d x ∈ C.C.cycles n := by
      refine ⟨?_,X.sq _ _ (A.small _ hx)⟩
      change X.d x ∈ C.fit n
      rw [← inter]
      exact ⟨A.down _ _ hx,by rw [eq_sub_of_add_eq he]
                              exact (B.fit _).sub_mem (hb.inside n hz.1) (B.down _ _ hy)⟩
    obtain ⟨t,ht,et⟩ := ca'.inject hn hd ⟨x,hx,rfl⟩
    change X.d t = X.d x at et
    apply hb.inject hn hz
    refine ⟨t+y,(B.fit _).add_mem (cb _ ht) hy,?_⟩
    change X.d (t+y) = z
    rw [map_add,et,he]
  · apply ((into e).map_surjective_iff n).mpr
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ca'.split_cycle inter bottom hn hz
    obtain ⟨u,hu,v,hv,h⟩ := ha.onto hn hx
    obtain ⟨s,hs,t,ht,k⟩ := hb.onto hn hy
    refine ⟨u+s,(R.C.cycles _).add_mem hu hs,v+t,
      AddSubgroup.mem_sup.mpr ⟨v,hv,t,ht,rfl⟩,?_⟩
    change X.d v = u-x at h
    change X.d t = s-y at k
    change X.d (v+t) = u+s-(x+y)
    rw [map_add,h,k,sub_add_sub_comm]

end HaefligerThurston.FiniteSlot.Computes
