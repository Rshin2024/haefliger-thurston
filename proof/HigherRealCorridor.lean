import HigherRealAmbientFields

/-!
# Nested differential ideals give the support corridor

The outer space consists of fields with coefficients annihilating the
intermediate ideal. This handles rings with zero divisors, and requires
no division by the cutoff.
-/

noncomputable section
namespace HaefligerThurston.WeightedJets
open Module LaurentPolynomial
open WeightedCE hiding act

variable {A R : Type} [CommRing A] [Algebra ℚ A] [DecidableEq R] [Fintype R]
    (B : Chart R A)

def region (H : Ideal (Series A)) := (Jets.fields R H).comap (entries B)
abbrev localFields (I : Ideal A) := region B (seriesIdeal I)

lemma region_mono {H K : Ideal (Series A)} (h : H ≤ K) : region B H ≤ region B K :=
  fun _ hv a => h (hv a)

lemma region_stable {H : Ideal (Series A)} (h : Jets.Stable (chart B) H) : Stable (region B H) := by
  intro x y hy
  rw [region,Submodule.mem_comap,entries_lie]
  exact (Jets.field_region h).mixed _ _ hy

lemma local_stable {I : Ideal A} (h : Jets.Stable B I) : Stable (localFields B I) :=
  region_stable B (series_stable h)

lemma region_distant {H : Ideal (Series A)} (h : Jets.Stable (chart B) H) :
    Distant (region B H) (region B (annihilator H)) := by
  intro x hx y hy
  apply entries_injective B
  rw [entries_lie,map_zero]
  funext a
  unfold vfBracket act
  rw [Finset.sum_eq_zero,Finset.sum_eq_zero,sub_zero]
  · rfl
  · exact fun i _ => hy i _ (h i _ (hx a))
  · intro i _
    rw [mul_comm]
    exact annihilator_stable h i _ (hy a) _ (hx i)

lemma coefficient (x : Total B) (n : ℤ) :
    (weights B).coeff x n = atom B n (fun a => (entries B x a).coeff n) := by
  induction x using fields_induction B with
  | zero => simp;exact (map_zero _).symm
  | add x y h k =>
    rw [map_add,Finsupp.add_apply,h,k,←map_add,map_add (entries B)]
    congr 1
  | one m v =>
    rw [(weights B).single m _ (atom_pure B m v)]
    have he (a : R) : (entries B (atom B m v) a).coeff n =
        if n=m then v a else 0 := by
      rw [entries_atom]
      change (Finsupp.single m (v a) : ℤ →₀ A) n = _
      simp [Finsupp.single_apply,eq_comm]
    by_cases h : n=m
    · subst n
      simp only [he,ite_true,Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h]
      have hz : (fun a => (entries B (atom B m v) a).coeff n) = 0 :=
        funext fun a => (he a).trans (ite_eq_right h)
      rw [hz,map_zero]

lemma respects (I : Ideal A) : Grading.Respects (weights B) (localFields B I) := by
  intro x hx n a
  rw [coefficient,entries_atom]
  exact term_mem I ((seriesIdeal_iff I _).mp (hx a) n) _

def clip (a : A) : End ℚ (Total B) :=
  (assemble B).comp (((LinearMap.mulLeft ℚ (C a)).compLeft R).comp (entries B))

lemma entries_clip (a : A) (x : Total B) (j : R) :
    entries B (clip B a x) j = C a * entries B x j := by
  rw [clip,LinearMap.comp_apply,entries_assemble]
  rfl

lemma clip_graded (a : A) : (weights B).Graded (clip B a) := by
  rintro n _ ⟨x,rfl⟩
  refine ⟨⟨fun j => a*x.val j,Submodule.mem_top⟩,?_⟩
  change atom B n (fun j => a*x.val j) = clip B a (atom B n x.val)
  apply entries_injective B
  funext j
  rw [entries_atom,entries_clip,entries_atom,const_term]

variable {I J H : Ideal A}

lemma clip_land (a : A) (ha : a ∈ J) (x : Total B) : clip B a x ∈ localFields B J := by
  intro j
  rw [entries_clip]
  exact (seriesIdeal J).mul_mem_right _ (term_mem J ha 0)

lemma clip_fix (p : Jets.Plateau H J) (x : Total B) (hx : x ∈ localFields B H) :
    clip B p.u x = x := by
  apply entries_injective B
  funext j
  rw [entries_clip]
  exact (series_plateau p).inner _ (hx j)

lemma clip_annihilates (a : A) (ha : a ∈ H) (x : Total B)
    (hx : x ∈ region B (annihilator (seriesIdeal H))) :
    clip B a x = 0 := by
  apply entries_injective B
  funext j
  rw [entries_clip,mul_comm,map_zero]
  exact hx j _ (term_mem H ha 0)

lemma clip_diff (p : Jets.Plateau H J) (x : Total B) :
    clip B p.u x - x ∈ region B (annihilator (seriesIdeal H)) := by
  intro j y hy
  rw [map_sub,Pi.sub_apply,entries_clip,sub_mul,mul_comm (C p.u),mul_assoc,
    show C p.u*y = y from (series_plateau p).inner _ hy,sub_self]

def cutoff (hi : Jets.Stable B I) (hh : Jets.Stable B H) (inc : I ≤ H)
    (p : Jets.Plateau H J) :
    Cut (weights B) (localFields B I) (region B (annihilator (seriesIdeal H))) (localFields B J) where
  χ := clip B p.u
  graded := clip_graded B _
  land := clip_land B _ p.outer
  fix x hx := clip_fix B p x (region_mono B (series_mono inc) hx)
  error x y := by
    have ho := region_stable B (annihilator_stable (series_stable hh))
    have h := ho.left (clip_diff B p x) (clip B p.u y)
    have k := ho x _ (clip_diff B p y)
    rw [sub_lie] at h
    rw [lie_sub] at k
    have e := Submodule.sub_mem _ (Submodule.add_mem _ h k) (clip_diff B p ⁅x,y⁆)
    rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at e
    exact e
  mixed x hx y := by
    have hm := region_mono B (series_mono inc)
    have e := region_distant B (series_stable hh) x (hm hx) _ (clip_diff B p y)
    rw [lie_sub] at e
    rw [err,clip_fix B p x (hm hx),clip_fix B p _ (hm ((local_stable B hi).left hx y))]
    exact e

variable {T : Type} [LinearOrder T] (F : T → Ideal A)
    (hs : ∀ s, Jets.Stable B (F s))
    (hp : ∀ a b, a < b → Jets.Plateau (F a) (F b))

omit [Algebra ℚ A] in
include hp in
lemma supports_mono : Monotone F := by
  intro a b h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (hp a b h).sub

include hs hp in
lemma corridor {s t : T} (h : s<t) :
    Corridor (weights B) (fun a => localFields B (F a)) s t
      (region B (annihilator (seriesIdeal (F s)))) where
  end_lt := h
  mono := fun _ _ h => region_mono B (series_mono (supports_mono _ hp h))
  stable a := local_stable B (hs a)
  outer := region_stable B (annihilator_stable (series_stable (hs s)))
  far a ha := fun x hx => region_distant B (series_stable (hs s)) x
    (region_mono B (series_mono (hp a s ha).sub) hx)
  split a b hab hbs := by
    let p := hp a b hab
    refine ⟨clip B p.u,clip_graded B _,clip_land B _ p.outer,clip_fix B p,?_⟩
    exact clip_annihilates B _ ((hp b s hbs).sub p.outer)

end HaefligerThurston.WeightedJets
