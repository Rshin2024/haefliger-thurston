import ThinArrayUniform

/-!
# Bounded commutator factorization in the actual thin tail group

One length works for all witnesses, all support radii and all arrays.
Each factor can use the original witness. The equation is an equality
of arrays after discarding one finite set of slots.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Summation Metric Filter
open scoped commutatorElement

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {w : Witness a} {x : I → Diff (D × P)} {J : ℕ}

def evaluate (i : I) : arrays a D P →* Diff (D × P) where
  toFun u := u.val i
  map_one' := rfl
  map_mul' _ _ := rfl

lemma columns {G : Type} [Group G] (f : ℕ → G × G) (J : ℕ) :
    val ((List.range J).map f) = run (fun i => ⁅(f i).1,(f i).2⁆) J := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,val_append,val_singleton,
      ih,run_succ]

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

def inflate (w : Witness a) (x : I → Diff (D × P)) :=
  fun i => linearChange (stretch D P (w.val i)) (x i)

def compress (w : Witness a) (x : I → Diff (D × P)) :=
  fun i => linearChange (stretch D P (w.val i)).symm (x i)

lemma Over.inflate (h : Over w x) : Uniform w (ThinArray.inflate w x) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  exact ⟨stretch_both (fun i => (abs_of_nonneg (w.nonneg i)).le) h.decay,R,hr,
    fun i => (fixes_linear _ (hR i) (stretch_maps _ _)).inside⟩

lemma Uniform.compress (h : Uniform w x) : Over w (ThinArray.compress w x) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  refine ⟨?_,R,hr,fun i =>
    fixes_linear _ (Inside.fixes (u:=x i) (hR i)) (shrink_maps _ _)⟩
  unfold ThinArray.compress
  simp only [stretch_inv]
  exact stretch_both (d:=fun i => -w.val i)
    (fun i => by rw [abs_neg,abs_of_nonneg (w.nonneg i)]) h.decay

theorem factor_array (h : Over w x) (b : ℕ) (Q : Estimate (D × P) b J)
    (hb : ∀ i, Inside (inflate w x i).val b) :
    ∃ W : Word (arrays a D P), W.length = J ∧
      (∀ z ∈ W, Over w z.1.val ∧ Over w z.2.val) ∧
      (val W).val =ᶠ[cofinite] x := by
  let y := inflate w x
  let f (k : ℕ) := fun i => (entry (Q.list (y i)) k).1
  let g (k : ℕ) := fun i => (entry (Q.list (y i)) k).2
  have hf (k) : Over w (compress w (f k)) := (factor_entries Q h.inflate k).1.compress
  have hg (k) : Over w (compress w (g k)) := (factor_entries Q h.inflate k).2.compress
  let pair : ℕ → arrays a D P × arrays a D P := fun k =>
    (⟨_,w,hf k⟩,⟨_,w,hg k⟩)
  refine ⟨(List.range J).map pair,by simp,?_,?_⟩
  · intro z hz
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨hf k,hg k⟩
  · filter_upwards [factor_valid Q h.inflate hb] with i hi
    let e := linearChange (stretch D P (w.val i)).symm
    change evaluate i (val ((List.range J).map pair)) = x i
    rw [columns,map_run]
    have he : run (fun k => evaluate i ⁅(pair k).1,(pair k).2⁆) J =
        e (run (fun k => ⁅(entry (Q.list (y i)) k).1,(entry (Q.list (y i)) k).2⁆) J) := by
      rw [show e _ = e.toMonoidHom _ from rfl,map_run]
      apply run_congr
      intro k _
      rw [map_commutatorElement,map_commutatorElement]
      rfl
    rw [he,val_padded _ _ (Q.width _),show val (Q.list (y i)) = y i from hi]
    exact linear_cancel _ _

theorem uniform_factor (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] :
    ∃ J : ℕ, ∀ {I : Type} {a : Weight I} {w : Witness a} {x : I → Diff (D × P)}, Over w x →
      ∃ W : Word (arrays a D P), W.length = J ∧
        (∀ z ∈ W, Over w z.1.val ∧ Over w z.2.val) ∧
        (val W).val =ᶠ[cofinite] x := by
  obtain ⟨J,h⟩ := Factor.Concrete.factors (D × P)
  refine ⟨J,?_⟩
  intro I a w x hx
  obtain ⟨b,hb⟩ := hx.inflate.radius
  exact factor_array hx b (h b).some hb

theorem perfect (a : Weight I) (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] :
    Perfect (tails a D P) := by
  intro g
  obtain ⟨x,rfl⟩ := project_surjective a D P g
  obtain ⟨w,hx⟩ := arrays_iff.mp x.property
  obtain ⟨_,hf⟩ := uniform_factor D P
  obtain ⟨W,_,_,he⟩ := hf hx
  exact ⟨onWord (project a) W,by rw [val_map]; exact project_eq.mpr he⟩

end HaefligerThurston.ThinArray
