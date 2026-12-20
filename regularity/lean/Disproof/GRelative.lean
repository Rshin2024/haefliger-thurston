import Disproof.GSubdivision
import FiniteDirect.Fold
import FiniteDirect.StripGaps

/-!
# Relative fragmentation of a spatial filler

The signed prism on the boundary preserves all previously blank levels.
Subtracting it from the folded chain preserves the boundary exactly.
Relative subdivision then makes every summand blank at some interior level.
-/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip FiniteTransport.Box
open FiniteTransport.Box.Fold
open Finsupp Set

/-- A prism over a chain only uses the readings of its supported simplices. -/
private lemma prism_support {X : Obj} {k : ℕ} (H : Movie X X) (z : X.Ch k)
    (P : X.simplex (k+1) → Prop)
    (h : ∀ x ∈ z.support, ∀ v : V (k+1) → V k × Bool, P (H.run x v)) :
    ∀ y ∈ (H.prism k z).support, P y := by
  let T := supported ℤ ℤ {y | P y}
  have he : H.prism k z ∈ T := by
    rw [Obj.expand z, map_sum]
    apply T.sum_mem
    intro x hx
    rw [map_zsmul, Movie.prism_gen]
    apply T.smul_mem
    exact render_supported (fun v : V (k+1) → V k × Bool => X.gen (H.run x v)) P
      (fun v => single_mem_supported ℤ 1 (h x hx v)) (Movie.band k)
  exact fun _ hy => he hy

variable [FiniteDirect.Regularity]
variable {n k m N : ℕ} {R : Region n} {r : Fin n} {a b ε t : ℝ}

/-- The affine restriction keeps a previously blank spatial level. -/
private lemma affine_blank {u : Germ R k} (h : Blank u r t)
    (v : V m → AffinePlot.Point k) : Blank ((affine R).read v u) r t := by
  intro s x hx he
  have hw := here_affine v (a := s) (h _ x hx he)
  exact ((rep_affine v u s x hx).and hw).mono fun _ e => e.1.trans e.2

/-- The graph changes the parameters only. A blank input germ stays blank,
including for the default zero reading used off the domain of the movie. -/
private lemma run_blank (W : Walls N r a b) (S : Stair N ε)
    {u : Germ R k} (h : Blank u r t) (v : Mark m k) :
    Blank (Fold.run W S u v) r t := by
  unfold Fold.run
  split
  · rename_i he
    intro s x hx ht
    exact (Fold.prism W S v).horizontal (p := (s,x))
      (he.choose_spec (s,x) hx) ((valid he.choose).chart s x hx) (h _ x hx ht)
  · intro s x hx _
    exact ((zero_iff (zero R m)).mp rfl) s x hx

/-- Fragment a chain without changing its already fragmented boundary. -/
theorem relative_fragment {n k : ℕ} {R : Region n}
    (hK : IsCompact R.K) (hB : R.B ⊆ R.K) (r : Fin n) {a b : ℝ} (ha : a < b)
    (z : (obj R).Ch (k+2))
    (hz : ∀ u ∈ ((obj R).d (k+1) z).support, ∃ t ∈ Ioo a b, Blank u r t) :
    ∃ w : (obj R).Ch (k+2), (obj R).d (k+1) w = (obj R).d (k+1) z ∧
      ∀ u ∈ w.support, ∃ t ∈ Ioo a b, Blank u r t := by
  classical
  let N := 2*(k+2+1)+1
  obtain ⟨W⟩ := Walls.exists_walls N r ha
  obtain ⟨ε,S,hs⟩ := exists_movie W hK hB z.support
  let H := movie W S R
  let y := H.send true (k+2) z
  let side := H.prism (k+1) ((obj R).d (k+1) z)
  let P : ∀ {j : ℕ}, (obj R).simplex j → Prop :=
    fun {_} u => ∃ t ∈ Ioo a b, Blank u r t
  have hp : ∀ {i j : ℕ} {x : (obj R).simplex j}, P x →
      ∀ v : V i → AffinePlot.Point j, P ((affine R).read v x) := by
    rintro i j x ⟨t,ht,hx⟩ v
    exact ⟨t,ht,affine_blank hx v⟩
  have hside : ∀ u ∈ side.support, P u := by
    apply prism_support H ((obj R).d (k+1) z)
    intro x hx v
    obtain ⟨t,ht,hx'⟩ := hz x hx
    exact ⟨t,ht,run_blank W S hx' v⟩
  have start : H.send false (k+2) z = z := by
    apply Obj.on_support (H.send false (k+2)) LinearMap.id z
    intro x _
    rw [Movie.send_gen, LinearMap.id_apply]
    exact congrArg (obj R).gen (movie_start W S x)
  have rel : (obj R).d (k+1) (y - side) = (obj R).d (k+1) z := by
    have hb := H.boundary z hs
    rw [start] at hb
    change (obj R).d (k+2) (H.prism (k+2) z) + side = y - z at hb
    have e : y - side = (obj R).d (k+2) (H.prism (k+2) z) + z := by
      apply sub_eq_iff_eq_add.mpr
      rw [add_right_comm, hb, sub_add_cancel]
    rw [e, map_add, Obj.d_sq, zero_add]
  obtain ⟨δ,hδ,hd⟩ := S.small_mesh (k := k+2) (Nat.lt_succ_self _)
  have small : ∀ x ∈ (y - side).support, ∀ v : V (k+2) → AffinePlot.Point (k+2),
      (∀ i j, dist (v i).val (v j).val < δ) → P ((affine R).read v x) := by
    intro x hx v hv
    rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hy|hu
    · obtain ⟨u,hz',rfl⟩ := send_mem H true z x hy
      obtain ⟨j,hj⟩ := hd v hv
      exact ⟨W.level j,W.bounds j,blank_of_flat W S (hs _ hz') hj⟩
    · exact hp (hside _ hu) v
  have old : ∀ x ∈ ((obj R).d (k+1) (y - side)).support, P x := by
    rw [rel]
    exact hz
  obtain ⟨w,hw,hp'⟩ := relative_subdivide (affine R) P hp (y - side) old hδ small
  exact ⟨w,hw.trans rel,hp'⟩

end HTNegative.Reverse
