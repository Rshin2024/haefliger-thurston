import FiniteDirect.EvenData
import FiniteCritical.ControlBounds

/-! # A uniform jet bound for products on disjoint closed supports

Near each source the product agrees either with the first permutation
or with the remaining product. Locality of every iterated derivative
therefore preserves the same bound throughout the list.
-/
noncomputable section
namespace HTFamily.G.Packing
open Equiv Filter
open scoped Topology

private lemma fixed_off {n : ℕ} {ι : Type} (s : List ι) (g : ι → D n) (U : ι → Set (E n))
    (hcl : ∀ i, IsClosed (U i)) (hs : ∀ i, Critical.Shift.Supported (U i) (g i))
    (x : E n) (hoff : ∀ i ∈ s, x ∉ U i) :
    ∀ᶠ y in 𝓝 x, (s.map g).prod y = y := by
  induction s with
  | nil => exact Eventually.of_forall (fun _ => rfl)
  | cons i s ih =>
    have hi : ∀ᶠ y in 𝓝 x, y ∉ U i :=
      (hcl i).isOpen_compl.eventually_mem (hoff i (by simp))
    have ht := ih (fun j hj => hoff j (List.mem_cons_of_mem i hj))
    filter_upwards [hi,ht] with y hy he
    change g i ((s.map g).prod y) = y
    rw [he]
    exact hs i y hy

private lemma local_bound {n r : ℕ} {f g : D n} {x : E n} {R ε : ℝ}
    (hg : Critical.Small r R ε g) (he : (f : E n → E n) =ᶠ[𝓝 x] (g : E n → E n)) :
    FiniteOrderTools.Rapid.At ((f : E n → E n) - id) r x ε := by
  have h : (f : E n → E n) - id =ᶠ[𝓝 x] (g : E n → E n) - id := by
    filter_upwards [he] with y hy
    exact congrArg (fun z : E n => z - y) hy
  intro j hj
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hg.size x j hj

theorem disjoint_prod {n r : ℕ} {ι : Type} (s : List ι) (hnd : s.Nodup)
    (g : ι → D n) (U : ι → Set (E n)) (hcl : ∀ i, IsClosed (U i))
    (hU : ∀ i, U i ⊆ Metric.closedBall (0 : E n) 1)
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hs : ∀ i, Critical.Shift.Supported (U i) (g i))
    {ε : ℝ} (he : 0 ≤ ε) (hg : ∀ i, Critical.Small r 6 ε (g i)) :
    Critical.Small r 1 ε ((s.map g).prod) := by
  induction s with
  | nil => exact (Critical.Small.one r 1).mono le_rfl he
  | cons i s ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hnd
    let f : D n := (s.map g).prod
    have hf : Critical.Small r 1 ε f := ih ht
    have fixes (x : E n) (hx : x ∈ U i) : ∀ᶠ y in 𝓝 x, f y = y := by
      apply fixed_off s g U hcl hs x
      intro j hj hxj
      have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
      exact Set.disjoint_left.mp (hd hne) hx hxj
    change Critical.Small r 1 ε (g i * f)
    refine ⟨((hs i).mono (hU i)).mul hf.supp, (hg i).regular.comp hf.regular,
      hf.back.comp (hg i).back, ?_⟩
    intro x
    by_cases hx : f x ∈ U i
    · have e : f x = x := f.injective (fixes (f x) hx).self_of_nhds
      have hxi : x ∈ U i := e ▸ hx
      apply local_bound (hg i)
      filter_upwards [fixes x hxi] with y hy
      exact congrArg (g i) hy
    · have hne : ∀ᶠ y in 𝓝 x, f y ∉ U i :=
        ((hcl i).isOpen_compl.preimage hf.regular.continuous).eventually_mem hx
      exact local_bound hf (hne.mono fun y hy => hs i (f y) hy)

end HTFamily.G.Packing
