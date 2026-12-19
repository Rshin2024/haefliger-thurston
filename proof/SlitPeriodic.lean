import SlitEquivalent

/-!
# Averaging preserves the common periodic seam collars
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Set Real Metric AffinePlot

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {n : ℕ} {C : I → Set (E × E)}

lemma raw_periodic (x : ambient a E) : x ∈ periodic a C ↔ Paired C (raw x) := by
  obtain ⟨u,hu⟩ := raw_fast x
  have e : hu.classOf = x := Subtype.ext (raw_eq _)
  exact (congrArg (fun z => z ∈ periodic a C) e.symm).to_iff.trans (periodic_iff hu)

lemma common_collar {x : Fin (n+1) → ambient a E} (h : ∀ j, x j ∈ periodic a C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in cofinite, ∀ j, ∀ p v, (p,v) ∈ C i →
      ∀ z, dist z p < ε → raw (x j) i (z+v) = raw (x j) i z + v := by
  choose r hr he using fun j => (raw_periodic _).mp (h j)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  refine ⟨r j,hr j,?_⟩
  filter_upwards [(eventually_all_finset Finset.univ).mpr (fun k _ => he k)] with i hi
  exact fun k p v hp z hz => hi k (Finset.mem_univ _) p v hp z
    (hz.trans_le (hj k (Finset.mem_univ _)))

lemma mix_translate (v : Fin (n+1) → E) (z : E) (t : Point n) :
    mix (fun j => v j + z) t.val = mix v t.val + z := by
  simp only [mix_apply,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,weights,one_smul]

variable [CompleteSpace E]

theorem periodic_closed (a : Weight I) (C : I → Set (E × E)) : Closed (periodic a C) := by
  intro n x t h
  obtain ⟨ε,hε,he⟩ := common_collar h
  apply (raw_periodic _).mpr
  refine ⟨ε,hε,?_⟩
  filter_upwards [he,average_spec x t] with i hi hj
  intro p v hp z hz
  rw [hj,hj]
  simp only [formula,hi _ p v hp z hz,mix_translate]

lemma unrestricted_closed (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : Closed (⊤ : Subgroup (ambient a E)) :=
  fun _ _ _ => Subgroup.mem_top _

def Medium (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] := {G : Subgroup (ambient a E) // Closed G}

def unrestricted (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : Medium a E := ⟨⊤,unrestricted_closed _ _⟩

def seamed (a : Weight I) (C : I → Set (E × E)) : Medium a E :=
  ⟨periodic a C,periodic_closed _ _⟩

namespace Medium

variable (G : Medium a E)

def blend (x : Fin (n+1) → G.val) (t : Choice I n) : G.val :=
  ⟨_,G.property (fun j => (x j).val) t (fun j => (x j).property)⟩

lemma blend_apply (x : Fin (n+1) → G.val) (t : Choice I n) :
    (G.blend x t).val = average (fun j => (x j).val) t := rfl

lemma blend_right (x : Fin (n+1) → G.val) (t : Choice I n) (g : G.val) :
    G.blend (fun j => x j * g) t = G.blend x t * g :=
  Subtype.ext (average_right (fun j => (x j).val) t g.val)

lemma blend_select {m : ℕ} (x : Fin (n+1) → G.val) (v : Fin (m+1) → Fin (n+1))
    (t : Choice I m) : G.blend x (pullChoice (corner ∘ v) t) = G.blend (x ∘ v) t :=
  Subtype.ext (average_select (fun j => (x j).val) v t)

lemma blend_corner (x : Fin (n+1) → G.val) (j : Fin (n+1)) :
    G.blend x (cornerAt I j) = x j :=
  Subtype.ext (average_corner (fun j => (x j).val) j)

lemma blend_const (x : G.val) (t : Choice I n) : G.blend (fun _ => x) t = x :=
  Subtype.ext (average_const x.val t)

def Respects {H : Type} [Group H] (φ : G.val →* H) :=
  ∀ {n : ℕ} (x y : Fin (n+1) → G.val) (t : Choice I n),
    (∀ j, φ (x j) = φ (y j)) → φ (G.blend x t) = φ (G.blend y t)

lemma respects_quotient (K : Subgroup (ambient a E)) [K.Normal] (h : Compatible K) :
    G.Respects (QuotientGroup.mk' (K.subgroupOf G.val)) := by
  intro n x y t he
  simp only [QuotientGroup.mk'_apply,QuotientGroup.eq] at he ⊢
  exact h (fun j => (x j).val) (fun j => (y j).val) t he

end Medium
end HaefligerThurston.ThinArray.Slit
