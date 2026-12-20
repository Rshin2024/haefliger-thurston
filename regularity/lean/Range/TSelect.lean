import Range.TNorm

/-! # Selecting and normalizing an ordered family of shape vertices -/
noncomputable section
namespace HTRange.Shape

variable {p B k l : ℕ} (s : Shape p B) (hB : 0 < B)

/-- A subtuple has a canonical normalized shape. -/
def select (u : Fin (k+1) ↪o Fin (s.dim+1)) : Shape p B where
  dim := k
  le := by
    have h := Fintype.card_le_of_injective _ u.injective
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact (Nat.le_of_succ_le_succ h).trans s.le
  V := normalize B (s.V ∘ u)
  normal := anchor_normalize hB _
  tag v := (Nat.sub_le _ _).trans (s.tag (u v))
  offset v i := (Nat.sub_le _ _).trans (s.offset (u v) i)

variable (u : Fin (k+1) ↪o Fin (s.dim+1))

@[simp] theorem select_dim : (s.select hB u).dim = k := rfl

@[simp] theorem select_V : (s.select hB u).V = normalize B (s.V ∘ u) := rfl

/-- The slot change for an ordered selection is its anchor. -/
def selectArrow : Arrow s (s.select hB u) where
  pos := u
  w := anchor B (s.V ∘ u)
  eqn v := (join_anchor_normalize hB (s.V ∘ u) v).symm

@[simp] theorem selectArrow_pos : (s.selectArrow hB u).pos = u := rfl

@[simp] theorem selectArrow_w : (s.selectArrow hB u).w = anchor B (s.V ∘ u) := rfl

/-- The order embedding omitting the specified vertex. -/
def facetPos (hd : 0 < s.dim) (i : Fin (s.dim+1)) : Fin (s.dim-1+1) ↪o Fin (s.dim+1) :=
  (Fin.castOrderIso (Nat.sub_add_cancel hd)).toOrderEmbedding.trans i.succAboveOrderEmb

variable (hd : 0 < s.dim) (i : Fin (s.dim+1))

def facet : Shape p B := s.select hB (s.facetPos hd i)

def facetArrow : Arrow s (s.facet hB hd i) := s.selectArrow hB (s.facetPos hd i)

@[simp] theorem facet_dim : (s.facet hB hd i).dim = s.dim-1 := rfl

@[simp] theorem facet_V :
    (s.facet hB hd i).V = normalize B (s.V ∘ s.facetPos hd i) := rfl

@[simp] theorem facetArrow_pos : (s.facetArrow hB hd i).pos = s.facetPos hd i := rfl

@[simp] theorem facetArrow_w : (s.facetArrow hB hd i).w = anchor B (s.V ∘ s.facetPos hd i) :=
  rfl

@[simp] theorem facetPos_apply (v : Fin (s.dim-1+1)) :
    s.facetPos hd i v = i.succAbove (Fin.cast (Nat.sub_add_cancel hd) v) := rfl

private theorem eq_of_dim_vertices {s t : Shape p B}
    (hd : s.dim = t.dim) (hv : HEq s.V t.V) : s = t := by
  cases s
  cases t
  cases hd
  cases eq_of_heq hv
  rfl

/-- The target of an arrow is determined by its positions. -/
theorem select_of_arrow {t : Shape p B} (f : Arrow s t) : s.select hB f.pos = t := by
  refine eq_of_dim_vertices rfl (heq_of_eq ?_)
  change normalize B (s.V ∘ f.pos) = t.V
  have he : s.V ∘ f.pos = fun v => join B f.w (t.V v) := funext f.eqn
  rw [he, normalize_join hB, normalize_of_anchor_eq_zero _ t.normal]

@[simp] theorem select_id : s.select hB (OrderEmbedding.id _) = s :=
  s.select_of_arrow hB (Arrow.id s)

variable (v : Fin (l+1) ↪o Fin (k+1))

@[simp] theorem select_select :
    (s.select hB u).select hB v = s.select hB (v.trans u) :=
  (s.select_of_arrow hB ((s.selectArrow hB u).trans
    ((s.select hB u).selectArrow hB v))).symm

private theorem anchor_of_pos {s t : Shape p B} (hb : 0 < B) (f : Arrow s t) :
    anchor B (s.V ∘ f.pos) = f.w := by
  have he : s.V ∘ f.pos = fun j => join B f.w (t.V j) := funext f.eqn
  rw [he, anchor_join hb, t.normal, join_zero]

theorem selectArrow_trans_w :
    join B (s.selectArrow hB u).w ((s.select hB u).selectArrow hB v).w =
      (s.selectArrow hB (v.trans u)).w :=
  (anchor_of_pos hB ((s.selectArrow hB u).trans ((s.select hB u).selectArrow hB v))).symm

theorem selectArrow_trans_map (a : Addr p) :
    ((s.select hB u).selectArrow hB v).map ((s.selectArrow hB u).map a) =
      (s.selectArrow hB (v.trans u)).map a := by
  unfold Arrow.map
  rw [join_assoc, s.selectArrow_trans_w hB u v]

private theorem heq_arrow {s t t' : Shape p B} (f : Arrow s t) (g : Arrow s t')
    (ht : t = t') (hp : HEq f.pos g.pos) (hw : f.w = g.w) : HEq f g := by
  cases ht
  cases f
  cases g
  cases eq_of_heq hp
  cases hw
  rfl

/-- Repeated selection is the single arrow of the composite embedding. -/
theorem selectArrow_trans :
    HEq ((s.selectArrow hB u).trans ((s.select hB u).selectArrow hB v))
      (s.selectArrow hB (v.trans u)) :=
  heq_arrow _ _ (s.select_select hB u v) HEq.rfl (s.selectArrow_trans_w hB u v)

end HTRange.Shape
