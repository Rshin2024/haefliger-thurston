import Range.LData
import Range.MModel

/-!
# Restriction commutes with moving and fixed changes of coordinates

Rebasing uses the inverse of each component separately. On the carrier
this inverse is determined by the old action and the source permutation.
Outside the new image the preimage under the base is outside the old
image, hence it is a common preimage for all entries. No inverse of the
chart is needed.
-/

noncomputable section
namespace HTRange.Local

open FiniteTransport Critical.Component Critical.Shift

variable {n r j k : ℕ} {M : Marks} {U V : Set (E n)}

private theorem carrier (x : XObj n r U k) (t : Δ k) :
    Supported U (x.val.val t) := by
  obtain ⟨L,_,hL,h⟩ := x.property
  exact (h t).mono hL

private theorem rebase_on {F : Δ k → E n → E n}
    {x : XObj n r U k} {y : XObj n r V k}
    (h : ∀ t a, a ∈ U → y.val.val t (F (origin k) a) = F t (x.val.val t a))
    (s t : Δ k) (a : E n) (ha : a ∈ U) :
    y.val.val t ((y.val.val s).symm (F s a)) =
      F t (x.val.val t ((x.val.val s).symm a)) := by
  have hm : (x.val.val s).symm a ∈ U := (carrier x s).inv.maps ha
  have hi : (y.val.val s).symm (F s a) = F (origin k) ((x.val.val s).symm a) := by
    apply (y.val.val s).symm_apply_eq.mpr
    rw [h s _ hm,(x.val.val s).apply_symm_apply]
  rw [hi,h t _ hm]

theorem Acts.reparam {F : Δ k → E n → E n} {x : YObj n r M U k} {y : YObj n r M V k}
    (h : Acts F x y) (p : Δ j → Δ k) (hp : Continuous p) :
    Acts (fun t => F (p t)) (x.reparam p hp) (y.reparam p hp) := by
  let s := p (origin j)
  refine ⟨fun t => rebase_on h.base s (p t),
    fun i l t => rebase_on (h.entry i l) s (p t),?_⟩
  intro i l t b hb
  let z := (y.base.val.val s).symm b
  have hz : z ∉ F (origin k) '' U := by
    rintro ⟨a,ha,he⟩
    apply hb
    refine ⟨x.base.val.val s a, (carrier x.base s).maps ha,?_⟩
    change F s (x.base.val.val s a) = b
    rw [← h.base s _ ha, he]
    exact (y.base.val.val s).apply_symm_apply _
  have hi : ((y.entry i l).val.val s).symm b = z := by
    apply ((y.entry i l).val.val s).symm_apply_eq.mpr
    rw [h.off i l s z hz]
    exact ((y.base.val.val s).apply_symm_apply _).symm
  change (y.entry i l).val.val (p t) (((y.entry i l).val.val s).symm b) =
    y.base.val.val (p t) z
  rw [hi,h.off i l (p t) z hz]

theorem Acts.pull {F : Δ k → E n → E n} {x : YObj n r M U k} {y : YObj n r M V k}
    (h : Acts F x y) (v : Fin (j+1) → Fin (k+1)) :
    Acts (fun t => F (stdSimplex.map v t)) (x.pull v) (y.pull v) :=
  h.reparam (stdSimplex.map v) (stdSimplex.continuous_map v)

theorem Sends.reparam {f : E n → E n} {x : XObj n r U k} {y : XObj n r V k}
    (h : Sends f x y) (p : Δ j → Δ k) (hp : Continuous p) :
    Sends f (x.reparam p hp) (y.reparam p hp) := by
  refine ⟨fun t => rebase_on (F:=fun _ => f) h.onSet (p (origin j)) (p t),?_⟩
  intro t a ha
  have he : (y.val.val (p (origin j))).symm a = a :=
    (y.val.val (p (origin j))).symm_apply_eq.mpr (h.off _ _ ha).symm
  change y.val.val (p t) ((y.val.val (p (origin j))).symm a) = a
  rw [he,h.off _ _ ha]

theorem Sends.pull {f : E n → E n} {x : XObj n r U k} {y : XObj n r V k}
    (h : Sends f x y) (v : Fin (j+1) → Fin (k+1)) : Sends f (x.pull v) (y.pull v) :=
  h.reparam (stdSimplex.map v) (stdSimplex.continuous_map v)

theorem Pushes.reparam {f : E n → E n} {x : YObj n r M U k} {y : YObj n r M V k}
    (h : Pushes f x y) (p : Δ j → Δ k) (hp : Continuous p) :
    Pushes f (x.reparam p hp) (y.reparam p hp) :=
  ⟨h.base.reparam p hp, fun i l => (h.entry i l).reparam p hp⟩

theorem Pushes.pull {f : E n → E n} {x : YObj n r M U k} {y : YObj n r M V k}
    (h : Pushes f x y) (v : Fin (j+1) → Fin (k+1)) :
    Pushes f (x.pull v) (y.pull v) :=
  h.reparam (stdSimplex.map v) (stdSimplex.continuous_map v)

end HTRange.Local
