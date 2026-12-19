import DerivativeOnto

/-!
# Injectivity by lifting a prescribed homotopy prism

The two caps encode the original maps, and the side encodes their
common boundary value throughout time.
-/
noncomputable section
namespace HaefligerThurston.DerivativeLift
open scoped Topology unitInterval
open Cells Cells.Prism Geometric.OrthoBar
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {i d : ℕ} {f : C(X,Y)} {x : X}

theorem fill_prism (hf : Fills (finish f) d) (hi : i+1 ≤ d)
    (caps : C(Cell i,X × X)) (sides : C(Skin i,C(I,X)))
    (e : ∀ z, endpoints (sides z) = caps (inc i z)) (b : C(Cell i × I,Y))
    (a : ∀ z ∈ shell i, f (assign caps sides z) = b z) :
    ∃ h : C(Cell i × I,X), ∀ z ∈ shell i, h z = assign caps sides z := by
  let p := (Prism.split i).comp (inc (i+1))
  have hp : Set.MapsTo p Set.univ (shell i) := by
    intro z _
    apply (Prism.boundary (p z).1 (p z).2).mp
    change (Prism.join i (Prism.split i (inc (i+1) z))).val ∈
      Metric.sphere (0 : Fin (i+1) → ℝ) 1
    rw [Prism.join_split]
    exact z.property
  let c : C(Skin (i+1),X) :=
    ⟨assign caps sides ∘ p, continuousOn_univ.mp
      ((on_shell caps sides e).comp p.continuous.continuousOn hp)⟩
  obtain ⟨u,_,_,h⟩ := disk hf hi (b.comp (Prism.split i)) c
    (fun z => a (p z) (hp (Set.mem_univ z)))
  refine ⟨u.comp (Prism.join i),?_⟩
  rintro ⟨z,t⟩ ht
  let s : Skin (i+1) := ⟨(Prism.join i (z,t)).val,(Prism.boundary z t).mpr ht⟩
  exact (h s).1.trans (congrArg (assign caps sides) (Prism.split_join z t))

theorem reflect (hf : Fills (finish f) d) (hi : i+1 ≤ d)
    (p q : GenLoop (Fin i) X x)
    (h : GenLoop.Homotopic (cubeMap f rfl p) (cubeMap f rfl q)) :
    GenLoop.Homotopic p q := by
  obtain ⟨L⟩ := h
  let caps : C(Cell i,X × X) :=
    ⟨fun t => (p (cube i t),q (cube i t)),
      (p.val.continuous.comp (cube i).continuous).prodMk
        (q.val.continuous.comp (cube i).continuous)⟩
  let sides : C(Skin i,C(I,X)) := ContinuousMap.const _ (ContinuousMap.const _ x)
  have e (z : Skin i) : endpoints (sides z) = caps (inc i z) :=
    Prod.ext (p.property _ (cube_edge (inc i z) z.property)).symm
      (q.property _ (cube_edge (inc i z) z.property)).symm
  let b : C(Cell i × I,Y) :=
    ⟨fun z => L (z.2,cube i z.1),
      L.continuous.comp (continuous_snd.prodMk ((cube i).continuous.comp continuous_fst))⟩
  have a (z : Cell i × I) (hz : z ∈ shell i) : f (assign caps sides z) = b z := by
    obtain ⟨t,u⟩ := z
    rcases hz with (k|k)|k
    · have he := cube_edge t k
      change f (assign caps sides (t,u)) = L (u,cube i t)
      rw [L.eq_fst _ he,show assign caps sides (t,u) = x from
        side caps sides ⟨t.val,k⟩ u]
      exact (congrArg f (p.property _ he)).symm
    · change u = 0 at k
      subst u
      rw [cap_zero caps sides e]
      exact (L.apply_zero (cube i t)).symm
    · change u = 1 at k
      subst u
      rw [cap_one caps sides e]
      exact (L.apply_one (cube i t)).symm
  obtain ⟨g,hg⟩ := fill_prism hf hi caps sides e b a
  refine ⟨{
    toFun := fun z => g (cell i z.2,z.1)
    continuous_toFun := g.continuous.comp
      (((cell i).continuous.comp continuous_snd).prodMk continuous_fst)
    map_zero_left := fun t => (hg (cell i t,0) (.inl (.inr rfl))).trans
      ((cap_zero caps sides e _).trans (congrArg p.val (cube_cell t)))
    map_one_left := fun t => (hg (cell i t,1) (.inr rfl)).trans
      ((cap_one caps sides e _).trans (congrArg q.val (cube_cell t)))
    prop' := ?_ }⟩
  intro s t ht
  have hm := cell_edge t ht
  exact (hg (cell i t,s) (.inl (.inl hm))).trans
    ((side caps sides ⟨_,hm⟩ s).trans (p.property t ht).symm)

theorem faithful (hf : Fills (finish f) d) (hi : i+1 ≤ d) (x : X) :
    Function.Injective (classes (x:=x) f rfl i) := by
  intro a b h
  obtain ⟨p,rfl⟩ := Quotient.exists_rep a
  obtain ⟨q,rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound (reflect hf hi p q (Quotient.exact h))

end HaefligerThurston.DerivativeLift
