import Range.TNorm
import Mathlib.Order.Preorder.Finite

/-! Face arrows are determined by their positions and act injectively on slots. -/

namespace HTRange.Arrow

variable {p B : ℕ} {s t u v : Shape p B}

/-- A normalized target has a vertex at depth zero. At this vertex the right
factor can be cancelled even for base zero. -/
@[ext] theorem ext (f g : Arrow s t) (h : f.pos = g.pos) : f = g := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => (t.V j).1)
  have hd : (t.V i).1 = 0 := hi.symm.trans (congrArg Prod.fst t.normal)
  rcases f with ⟨fp, fw, fe⟩
  rcases g with ⟨gp, gw, ge⟩
  change fp = gp at h
  subst gp
  have hw : join B fw (t.V i) = join B gw (t.V i) := (fe i).symm.trans (ge i)
  have hfg : fw = gw := by
    refine Prod.ext (Nat.add_right_cancel (congrArg Prod.fst hw)) ?_
    funext j
    have he := congrFun (congrArg Prod.snd hw) j
    simpa only [join, hd, pow_zero, one_mul, Nat.add_right_cancel_iff] using he
  subst gw
  rfl

@[simp] theorem id_trans (f : Arrow s t) : (id s).trans f = f :=
  ext _ _ rfl

@[simp] theorem trans_id (f : Arrow s t) : f.trans (id t) = f :=
  ext _ _ rfl

theorem trans_assoc (f : Arrow s t) (g : Arrow t u) (h : Arrow u v) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  ext _ _ rfl

theorem dim_le (f : Arrow s t) : t.dim ≤ s.dim := by
  have h := Fintype.card_le_of_injective f.pos f.pos.injective
  simpa only [Fintype.card_fin, Nat.succ_le_succ_iff] using h

theorem eq_of_dim_eq (f : Arrow s t) (hB : 0 < B) (h : t.dim = s.dim) : s = t := by
  rcases s with ⟨d, _, V, hV, _, _⟩
  rcases t with ⟨e, _, W, hW, _, _⟩
  change e = d at h
  subst e
  have hp : StrictMono (fun i : Fin (d+1) => (f.pos i : Fin (d+1))) :=
    f.pos.strictMono
  have he : V = fun i => join B f.w (W i) := by
    funext i
    exact (congrArg V (hp.apply_eq (x := i)).symm).trans (f.eqn i)
  have hw : f.w = 0 := by
    have hn := anchor_join hB f.w W
    rw [← he, hV, hW, join_zero] at hn
    exact hn.symm
  have hVW : V = W := by simpa only [hw, zero_join] using he
  subst W
  rfl

theorem dim_lt_of_ne (f : Arrow s t) (hB : 0 < B) (hne : s ≠ t) : t.dim < s.dim :=
  lt_of_le_of_ne f.dim_le (fun h => hne (f.eq_of_dim_eq hB h))

theorem map_injective (f : Arrow s t) (hB : 0 < B) : Function.Injective f.map :=
  fun _ _ h => join_right_cancel hB f.w h

theorem map_mem (f : Arrow s t) (hB : 0 < B) {a : Addr p} (ha : a ∈ s.slots) :
    f.map a ∈ t.slots := by
  have hv (i : Fin (t.dim+1)) : Legal B (join B (f.map a) (t.V i)) := by
    rw [map, join_assoc, ← f.eqn]
    exact ha.2 _
  refine ⟨?_, hv⟩
  intro j
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hB (t.V 0).1)
  rw [Nat.mul_comm (B ^ (t.V 0).1) (B ^ (f.map a).1), ← pow_add]
  exact (Nat.le_add_right _ _).trans (hv 0 j)

end HTRange.Arrow
