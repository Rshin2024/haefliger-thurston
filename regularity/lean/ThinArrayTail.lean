import ThinArrayCore

/-!
# Germs at infinity and restrictions of actual arrays

The quotient uses a common finite discard for equality of any two
array elements. Restriction to any set of indices and extension by the
identity preserve a given witness.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter

variable {I J D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {w : Witness a}
  {x y : I → Diff (D × P)}

def germ {G : Type} [Group G] : (I → G) →* Germ (cofinite : Filter I) G where
  toFun x := ↑x
  map_one' := rfl
  map_mul' _ _ := rfl

lemma germ_eq {G : Type} [Group G] {x y : I → G} :
    germ x = germ y ↔ x =ᶠ[cofinite] y := Germ.coe_eq

def tails (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  (arrays a D P).map germ

def project (a : Weight I) : arrays a D P →* tails a D P :=
  (germ.comp (arrays a D P).subtype).codRestrict (tails a D P)
    (fun x => Subgroup.mem_map.mpr ⟨x.val,x.property,rfl⟩)

lemma project_eq {u v : arrays a D P} :
    project a u = project a v ↔ u.val =ᶠ[cofinite] v.val := by
  rw [← Subtype.val_inj]
  exact germ_eq

lemma project_surjective (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Function.Surjective (project a (D:=D) (P:=P)) := by
  intro u
  obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp u.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

lemma tails_iff [ProperSpace D] [ProperSpace P] :
    germ x ∈ tails a D P ↔ x ∈ arrays a D P := by
  constructor
  · intro h
    obtain ⟨y,⟨w,hy⟩,e⟩ := Subgroup.mem_map.mp h
    exact ⟨w,hy.congr (germ_eq.mp e)⟩
  · exact fun h => Subgroup.mem_map.mpr ⟨x,h,rfl⟩

lemma Over.pull (h : Over w x) (f : J → I) (hf : Tendsto f cofinite cofinite) :
    Over (w.pull f hf) (x ∘ f) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  exact ⟨h.decay.along f (fun _ => le_rfl),R,hr,fun _ => hR _⟩

def cut {G : Type} [Group G] (s : Set I) (x : I → G) := by
  classical
  exact fun i => if i ∈ s then x i else 1

lemma cut_mem {G : Type} [Group G] (x : I → G) {s : Set I} {i : I} (hi : i ∈ s) :
    cut s x i = x i := by classical exact ite_eq_left hi

lemma cut_out {G : Type} [Group G] (x : I → G) {s : Set I} {i : I} (hi : i ∉ s) :
    cut s x i = 1 := by classical exact ite_eq_right hi

lemma cut_inv {G : Type} [Group G] (s : Set I) (x : I → G) : (cut s x)⁻¹ = cut s x⁻¹ := by
  funext i
  by_cases h : i ∈ s
  · rw [Pi.inv_apply,cut_mem _ h,cut_mem _ h,Pi.inv_apply]
  · rw [Pi.inv_apply,cut_out _ h,cut_out _ h,inv_one]

lemma decay_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : I → ℝ}
    {u : I → Diff E} (s : Set I) (h : Decays v u) : Decays v (cut s u) := by
  intro n
  obtain ⟨c,hc,he⟩ := h n
  refine ⟨c,hc,?_⟩
  intro i
  by_cases hi : i ∈ s
  · rw [cut_mem _ hi]
    exact he i
  · rw [cut_out _ hi]
    exact (Size.one _).mono le_rfl (he i).nonneg

lemma Over.cut (h : Over w x) (s : Set I) : Over w (ThinArray.cut s x) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  refine ⟨⟨decay_cut s h.decay.1,by rw [cut_inv]; exact decay_cut s h.decay.2⟩,R,hr,?_⟩
  intro i
  by_cases hi : i ∈ s
  · rw [cut_mem _ hi]
    exact hR i
  · rw [cut_out _ hi]
    exact fun _ _ => rfl

def mask (a : Weight I) (s : Set I) : arrays a D P →* arrays a D P where
  toFun u := ⟨cut s u.val,by
    obtain ⟨w,h⟩ := arrays_iff.mp u.property
    exact ⟨w,h.cut s⟩⟩
  map_one' := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact cut_mem _ hi
    · exact cut_out _ hi
  map_mul' u v := by
    apply Subtype.ext
    funext i
    change cut s (u.val * v.val) i = cut s u.val i * cut s v.val i
    by_cases hi : i ∈ s
    · rw [cut_mem _ hi,cut_mem _ hi,cut_mem _ hi]
      rfl
    · rw [cut_out _ hi,cut_out _ hi,cut_out _ hi,one_mul]

end HaefligerThurston.ThinArray
