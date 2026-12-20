import FiniteDirect.StripMayer

/-! Pass from arbitrary gap labels on a fragmented cycle to a finite union. -/
noncomputable section
namespace FiniteOrderTools.Strip

variable {X : Obj} {α : Type} {N : ℕ}

theorem Part.finite_labels (P : α → Part X) {k : ℕ} {z : X.Ch k}
    (h : ∀ x ∈ z.support, ∃ i, (P i).mem x) :
    ∃ S : Finset α, (Part.any P S).Support z := by
  classical
  choose f hf using fun x : z.support => h x.val x.property
  refine ⟨Finset.univ.image f,fun x hx => ?_⟩
  exact ⟨f ⟨x,hx⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hf ⟨x,hx⟩⟩

theorem Acyclic.fragment (P : α → Part X) (h : X.Reduced) {N : ℕ}
    (single : ∀ i, Acyclic (P i).obj N)
    (multi : ∀ T : Finset α, 2 ≤ T.card → Acyclic (Part.all P T).obj (N-1))
    (split : ∀ p : ℕ, p+1 ≤ N → ∀ z : X.Ch (p+1), X.d p z = 0 →
      ∃ w : X.Ch (p+2), ∀ x ∈ (z + X.d (p+1) w).support, ∃ i, (P i).mem x) :
    Acyclic X N := by
  intro p hp z hz
  obtain ⟨w,hw⟩ := split p hp z hz
  obtain ⟨S,hs⟩ := Part.finite_labels P hw
  have a := Part.mayer P S h (fun i _ => single i) (fun T _ => multi T)
  obtain ⟨v,_,e⟩ := a p hp _ hs (by rw [map_add,hz,X.d_sq,add_zero])
  exact ⟨v-w,by rw [map_sub,e,add_sub_cancel_right]⟩

end FiniteOrderTools.Strip
