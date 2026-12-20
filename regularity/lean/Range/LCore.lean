import Range.LData
import Range.MModel

/-! # Exterior equality under moving coordinates -/
noncomputable section
namespace HTRange.Local
open FiniteTransport Critical.Component Critical.Shift

variable {n r k : ℕ} {M : Marks} {U V : Set (E n)}
    {x x' : YObj n r M U k} {y y' : YObj n r M V k}
    {F : Δ k → E n → E n}

theorem supported (p : XObj n r U k) (t : Δ k) : Supported U (p.val.val t) := by
  obtain ⟨_,_,h,g⟩ := p.property
  exact (g t).mono h

theorem w_supported (x : YObj n r M U k) (i : M.B) (l : Fin (M.len i)) (t : Δ k) :
    Supported U (x.w i l t) :=
  (supported x.base t).inv.mul (supported (x.entry i l) t)

theorem Acts.w (h : Acts F x y) (i : M.B) (l : Fin (M.len i))
    (t : Δ k) (a : E n) (ha : a ∈ U) :
    y.w i l t (F (origin k) a) = F (origin k) (x.w i l t a) := by
  apply (y.base.val.val t).injective
  rw [y.w_apply,h.entry i l t a ha,
    h.base t _ ((w_supported x i l t).maps ha),x.w_apply]

theorem Acts.w_off (h : Acts F x y) (i : M.B) (l : Fin (M.len i))
    (t : Δ k) (b : E n) (hb : b ∉ F (origin k) '' U) : y.w i l t b = b := by
  apply (y.base.val.val t).injective
  rw [y.w_apply,h.off i l t b hb]

theorem Acts.allActive (h : Acts F x y) : y.allActive ⊆ F (origin k) '' x.allActive := by
  rintro b ⟨i,hi⟩
  obtain ⟨l,t,ht⟩ := (y.mem_active i b).mp hi
  by_cases hb : b ∈ F (origin k) '' U
  · obtain ⟨a,ha,rfl⟩ := hb
    refine ⟨a,⟨i,(x.mem_active i a).mpr ⟨l,t,?_⟩⟩,rfl⟩
    intro e
    exact ht ((h.w i l t a ha).trans (congrArg _ e))
  exact (ht (h.w_off i l t b hb)).elim

theorem active_in (x : YObj n r M U k) : x.allActive ⊆ U := by
  rintro a ⟨i,hi⟩
  obtain ⟨l,t,ht⟩ := (x.mem_active i a).mp hi
  exact not_not.mp (fun ha => ht (w_supported x i l t a ha))

theorem Acts.respects (h : Acts F x y) (h' : Acts F x' y')
    (e : x.Same x') : y.cls = y'.cls := by
  apply YObj.cls_eq.mpr
  constructor
  · intro i l t
    apply Equiv.ext
    intro b
    by_cases hb : b ∈ F (origin k) '' U
    · obtain ⟨a,ha,rfl⟩ := hb
      rw [h.w i l t a ha,h'.w i l t a ha,e.1 i l t]
    rw [h.w_off i l t b hb,h'.w_off i l t b hb]
  · intro t b hb
    obtain ⟨a,ha,rfl⟩ := h.allActive hb
    rw [h.base t a (active_in x ha),h'.base t a (active_in x ha),e.2 t ha]

theorem Acts.unique (h : Acts F x y) (h' : Acts F x y') : y.cls = y'.cls :=
  h.respects h' (YObj.Same.refl x)

theorem Acts.congr {G : Δ k → E n → E n} (h : Acts F x y)
    (e : ∀ s a, a ∈ U → F s a = G s a) : Acts G x y := by
  refine ⟨?_,?_,?_⟩
  · intro t a ha
    rw [← e _ _ ha, h.base t a ha,e _ _ ((supported x.base t).maps ha)]
  · intro i l t a ha
    rw [← e _ _ ha, h.entry i l t a ha,e _ _ ((supported (x.entry i l) t).maps ha)]
  · intro i l t b hb
    apply h.off
    rintro ⟨a,ha,rfl⟩
    exact hb ⟨a,ha,(e _ _ ha).symm⟩

theorem Sends.unique {f : E n → E n} {p : XObj n r U k} {q q' : XObj n r V k}
    (h : Sends f p q) (h' : Sends f p q') : q = q' := by
  apply XObj.ext
  intro t
  apply Equiv.ext
  intro a
  by_cases ha : a ∈ f '' U
  · obtain ⟨b,hb,rfl⟩ := ha
    exact (h.onSet t b hb).trans (h'.onSet t b hb).symm
  exact (h.off t a ha).trans (h'.off t a ha).symm

theorem Pushes.unique {f : E n → E n} (h : Pushes f x y) (h' : Pushes f x y') : y = y' :=
  YObj.ext (h.base.unique h'.base) fun i l => (h.entry i l).unique (h'.entry i l)

end HTRange.Local
