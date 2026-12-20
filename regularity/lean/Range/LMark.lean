import Range.LData
import Range.MY

/-!
# Fixed and varying changes of chart on marked tuples

A discrepancy in the target must come from a discrepancy in the source.
Injectivity on the carrier makes its preimage unique across blocks.
The subsequent left multiplication uses the same permutation in every
coordinate, so it preserves all the discrepancy sets.
-/
noncomputable section
namespace HTRange.Local
open FiniteTransport Critical.Component Equiv

variable {n r k : ℕ} {M : Marks} {U V : Set (E n)}

private theorem source_point {f : E n → E n} {b : ℕ}
    {x : XObj n r U k} {y : XObj n r V k}
    {u : Fin b → XObj n r U k} {v : Fin b → XObj n r V k}
    (h : Sends f x y) (e : ∀ l, Sends f (u l) (v l)) {z : E n}
    (hz : z ∈ moved y v) : ∃ a ∈ U, f a = z ∧ a ∈ moved x u := by
  obtain ⟨l,t,ht⟩ := hz
  have mem : z ∈ f '' U := by
    by_contra off
    exact ht (((e l).off t z off).trans (h.off t z off).symm)
  obtain ⟨a,ha,rfl⟩ := mem
  refine ⟨a,ha,rfl,l,t,?_⟩
  intro eq
  apply ht
  rw [(e l).onSet t a ha,h.onSet t a ha,eq]

theorem CanPush.marked {f : E n → E n} (hf : CanPush r U V f)
    (hi : Set.InjOn f U) (x : YObj n r M U k) :
    ∃ y : YObj n r M V k, Pushes f x y := by
  obtain ⟨y,hy⟩ := hf x.base
  choose v hv using fun i l => hf (x.entry i l)
  refine ⟨⟨y,v,?_⟩,hy,hv⟩
  intro i j h
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨a,ha,ea,h₁⟩ := source_point hy (hv i) hz
  obtain ⟨b,hb,eb,h₂⟩ := source_point hy (hv j) hw
  have he : b = a := hi hb ha (eb.trans ea.symm)
  exact Set.disjoint_left.mp (x.disjoint h) h₁ (he ▸ h₂)

private theorem stays (x : XObj n r U k) (t : Δ k) {a : E n} (ha : a ∈ U) :
    x.val.val t a ∈ U := by
  obtain ⟨L,_,hL,hs⟩ := x.property
  by_cases h : a ∈ L
  · exact hL ((hs t).maps h)
  rwa [hs t _ h]

private def leftPlot (A x : XObj n r V k) : XObj n r V k := by
  refine ⟨⟨fun t => A.val.val t * x.val.val t, A.val.regular.mul x.val.regular, ?_⟩,?_⟩
  · rw [A.val.start, x.val.start, one_mul]
  obtain ⟨K,hK,hKV,hA⟩ := A.property
  obtain ⟨L,hL,hLV,hx⟩ := x.property
  refine ⟨K ∪ L, hK.union hL, Set.union_subset hKV hLV, ?_⟩
  intro t a ha
  rw [Perm.mul_apply,hx t a (fun e => ha (.inr e)),hA t a (fun e => ha (.inl e))]

private theorem left_moved (A y : XObj n r V k) {b : ℕ}
    (v : Fin b → XObj n r V k) :
    moved (leftPlot A y) (fun l => leftPlot A (v l)) = moved y v := by
  ext z
  change (∃ l t, A.val.val t ((v l).val.val t z) ≠ A.val.val t (y.val.val t z)) ↔
    ∃ l t, (v l).val.val t z ≠ y.val.val t z
  exact exists_congr fun _ => exists_congr fun t => (A.val.val t).injective.ne_iff

private def leftTuple (A : XObj n r V k) (y : YObj n r M V k) : YObj n r M V k where
  base := leftPlot A y.base
  entry i l := leftPlot A (y.entry i l)
  disjoint := by
    intro i j h
    rw [left_moved A y.base (y.entry i),left_moved A y.base (y.entry j)]
    exact y.disjoint h

private theorem left_on {f : E n → E n} {F : Δ k → E n → E n}
    (A : XObj n r V k) (ha : ∀ t a, a ∈ U → A.val.val t (f a) = F t a)
    {x : XObj n r U k} {y : XObj n r V k} (hy : Sends f x y)
    (t : Δ k) (a : E n) (hu : a ∈ U) :
    (leftPlot A y).val.val t (f a) = F t (x.val.val t a) := by
  change A.val.val t (y.val.val t (f a)) = _
  rw [hy.onSet t a hu, ha t _ (stays x t hu)]

theorem shifted {f : E n → E n} (h : CanPush r U V f) (hi : Set.InjOn f U)
    {F : Δ k → E n → E n} (he : F (origin k) = f)
    (A : XObj n r V k) (ha : ∀ t a, a ∈ U → A.val.val t (f a) = F t a)
    (x : YObj n r M U k) : ∃ y : YObj n r M V k, Acts F x y := by
  obtain ⟨y,hy⟩ := h.marked hi x
  refine ⟨leftTuple A y,?_,?_,?_⟩
  · rw [he]
    exact left_on A ha hy.base
  · rw [he]
    exact fun i l => left_on A ha (hy.entry i l)
  · rw [he]
    intro i l t b hb
    change A.val.val t ((y.entry i l).val.val t b) = A.val.val t (y.base.val.val t b)
    rw [(hy.entry i l).off t b hb,hy.base.off t b hb]

end HTRange.Local
