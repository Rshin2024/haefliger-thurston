import ThinPlotModel

/-!
# The finite-discard relation on chains

Use the germ, as finite subsets increase, of the whole masked chain.
Its equality yields a literal finite set after which the simultaneous
chain identity holds. Vertex evaluation needs no such quotient.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot Refinement

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {n : ℕ}

abbrev Rem (a : Weight I) (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (n : ℕ) :=
  Germ (atTop : Filter (Finset I)) (Chains a D P n)

def remainder (n : ℕ) : Chains a D P n →+ Rem a D P n where
  toFun v := ↑(fun s => chop s n v)
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall (fun _ => map_zero _))
  map_add' _ _ := Germ.coe_eq.mpr (Eventually.of_forall (fun _ => map_add _ _ _))

lemma remainder_eq {v u : Chains a D P n} :
    remainder n v = remainder n u ↔
      ∀ᶠ s : Finset I in atTop, chop s n v = chop s n u := Germ.coe_eq

lemma remainder_generator {σ τ : Simplex a D P n} (h : σ.val =ᶠ[cofinite] τ.val) :
    remainder n (generator σ) = remainder n (generator τ) :=
  remainder_eq.mpr (chop_equal h)

lemma render_target {X A B : Type} [AddCommGroup A] [AddCommGroup B]
    (F : (Fin n → X) → A) (L : A →+ B) (z : Tuples.Raw X) :
    Stairs.render (fun v => L (F v)) z = L (Stairs.render F z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change Stairs.render _ (Tuples.word l) = L (Stairs.render F (Tuples.word l))
    by_cases h : l.length = n
    · obtain ⟨v,rfl⟩ := Stairs.vector_of_length l h
      rw [Stairs.render_vector,Stairs.render_vector]
    · rw [Stairs.render_zero _ h,Stairs.render_zero _ h,map_zero]

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

def modelRaw (n : ℕ) : Tuples.Raw (tails a D P) →+ Chains a D P n :=
  Stairs.render (fun v => generator (model v))

lemma modelRaw_translate (g : tails a D P) (z : Tuples.Raw (tails a D P)) :
    modelRaw n (Tuples.reindex (fun t => t*g) z) = modelRaw n z := by
  rw [modelRaw,Stairs.render_map]
  simp only [model_translate]

lemma modelRaw_boundary (n : ℕ) (z : Tuples.Raw (tails a D P)) :
    remainder n (boundary n (modelRaw (n+1) z)) =
      remainder n (modelRaw n (Tuples.boundary _ z)) := by
  let F := fun v : Fin (n+2) → tails a D P => generator (model v)
  let G := fun v : Fin (n+1) → tails a D P => generator (model v)
  let B := (remainder n).comp (boundary (a:=a) (D:=D) (P:=P) n).toAddMonoidHom
  have e : ∀ v, B (F v) = ∑ i : Fin (n+2), (-1:ℤ)^i.val •
      remainder n (G (fun j => v (i.succAbove j))) := by
    intro v
    change remainder n (boundary _ (generator (model v))) = _
    rw [boundary_generator,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,remainder_generator (model_face v i)]
    rfl
  have h := Stairs.render_boundary F (fun v => remainder n (G v)) B e z
  rw [render_target G (remainder n)] at h
  exact h

lemma modelRaw_read {z : Tuples.Raw (tails a D P)}
    (h : z ∈ Tuples.words (fun l => l.length = n+1)) :
    read n (modelRaw n z) = Tail.Bar.raw _ z := by
  apply eq_of_span (f:=(read n).toAddMonoidHom.comp (modelRaw n)) (g:=Tail.Bar.raw _) _ h
  rintro _ ⟨l,hl,rfl⟩
  obtain ⟨v,rfl⟩ := Stairs.vector_of_length l hl
  change read n (modelRaw n (Tuples.word (List.ofFn v))) = _
  rw [modelRaw,Stairs.render_vector,read_model]
  rfl

end HaefligerThurston.ThinArray
