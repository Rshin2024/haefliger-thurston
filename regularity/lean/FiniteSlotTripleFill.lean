import FiniteSlotTriple

/-!
# In the first possible degree only the inner projection remains
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Split
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup Assembly

variable {I O M L : Model} {A : Action M} {C : Action O} {J W : Type} {n p : ℕ}
  {F : Product I (both O M) L} {B : Action I}
  {Q : Equations A J} {R : J → Test C} {H : J → AddSubgroup (FreeAbelianGroup W)}
  {z v : Col W L}

variable [Finite W]

theorem outer (h : Split F B C Q R H (n+1) z) (hd : L.d.comp z = 0)
    (tail : ∀ i, 0 < i → i < n+1 → Q.Fills i) :
    ∃ v : Col W L, Split F B C Q R H (n+2) v ∧
      L.d.comp v = F.axis₂.linear.comp (F.second.linear.comp z) := by
  let G := swap (factor O M)
  let x := F.second.linear.comp z
  have dx : (both O M).d.comp x = 0 := by
    apply AddMonoidHom.ext
    intro w
    change (both O M).d (F.second.linear (z w)) = 0
    rw [F.second.commute,show L.d (z w) = 0 from DFunLike.congr_fun hd w,map_zero]
  obtain ⟨y,he,hs,dy,hy,_⟩ := G.relative_fill C tail H R (z:=x)
    (fun w => (product_ker_swap _ _).mp (F.ker_second (h.compact w)))
    (fun j w hw => (product_ker_swap _ _).mp (F.ker_second (h.sheet j w hw))) dx h.tail
  refine ⟨F.axis₂.linear.comp y,⟨fun w =>
    F.axis₂_kernel _ ((product_ker_swap _ _).mpr (he w)),
    fun j w hw => F.axis₂_kernel _ ((product_ker_swap _ _).mpr (hs j w hw)),?_⟩,?_⟩
  · apply AddMonoidHom.ext
    intro w
    change (factor O M).second.linear (F.second.linear (F.axis₂.linear (y w))) = 0
    rw [F.axis₂_second]
    exact DFunLike.congr_fun hy w
  apply AddMonoidHom.ext
  intro w
  change L.d (F.axis₂.linear (y w)) = F.axis₂.linear (x w)
  rw [F.axis₂.commute,show (both O M).d (y w) = x w from DFunLike.congr_fun dy w]

theorem project (h : Split F B C Q R H (n+1) z) (hd : L.d.comp z = 0)
    (tail : ∀ i, 0 < i → i < n+1 → Q.Fills i)
    (low : Basis.AcyclicBelow I.complex (n+1)) :
    ∃ v : Col W L, Split F B C Q R H (n+2) v ∧
      L.d.comp v = z - F.axis₁.linear.comp (F.first.linear.comp z) := by
  obtain ⟨y,hy,ey⟩ := h.outer hd tail
  refine ⟨_,h.fill.add hy,?_⟩
  rw [AddMonoidHom.comp_add,ey]
  apply AddMonoidHom.ext
  intro w
  change L.d (F.fill (z w)) + F.axis₂.linear (F.second.linear (z w)) =
    z w - F.axis₁.linear (F.first.linear (z w))
  rw [F.axis_formula low (h.grade w) (DFunLike.congr_fun hd w),sub_add_cancel]

theorem below (h : Split F B C Q R H (n+1) z) (hd : L.d.comp z = 0)
    (tail : ∀ i, 0 < i → i < n+1 → Q.Fills i)
    (low : Basis.AcyclicBelow I.complex p) (hn : n+1 < p) :
    ∃ v : Col W L, Split F B C Q R H (n+2) v ∧ L.d.comp v = z := by
  obtain ⟨y,hy,ey⟩ := h.project hd tail (fun i e f => low i e (f.trans hn))
  refine ⟨_,hy.add h.axis₁,?_⟩
  rw [AddMonoidHom.comp_add,ey]
  apply AddMonoidHom.ext
  intro w
  change z w - F.axis₁.linear (F.first.linear (z w)) +
      L.d (F.axis₁.linear (I.primitive (F.first.linear (z w)))) = z w
  rw [F.fill_axis₁ low hn (h.grade w) (DFunLike.congr_fun hd w),sub_add_cancel]

theorem selected (h : Split F B C Q R H (n+1) z) (hd : L.d.comp z = 0)
    (tail : ∀ i, 0 < i → i < n+1 → Q.Fills i)
    (low : Basis.AcyclicBelow I.complex (n+1)) (j : J) (e : H j = ⊤) :
    ∃ v : Col W L, Split F B C Q R H (n+2) v ∧ L.d.comp v = z := by
  obtain ⟨y,hy,ey⟩ := h.project hd tail low
  refine ⟨_,hy,?_⟩
  have hx : F.first.linear.comp z = 0 := AddMonoidHom.ext (fun w =>
    h.first_zero j w (by rw [e];exact AddSubgroup.mem_top _))
  rwa [hx,AddMonoidHom.comp_zero,sub_zero] at ey

end HaefligerThurston.FiniteSlot.Split
