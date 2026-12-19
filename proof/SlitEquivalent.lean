import SlitAverage

/-!
# Uniform agreement of normalized maps away from a region

The difference x⁻¹y fixes a point exactly when the two maps agree
there. Thus taking affine combinations preserves a common region
itself. Normality is used later for constant right normalization.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Set Real Metric AffinePlot

variable {I E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {x y : ambient a E} {U : Region a E} {m n : ℕ}

lemma raw_member (x : ambient a E) :
    x ∈ U.mark ↔ ∃ w : Witness a, U.Fits w (raw x) := by
  obtain ⟨u,hu⟩ := raw_fast x
  have e : hu.classOf = x := Subtype.ext (raw_eq _)
  exact (congrArg (fun z => z ∈ U.mark) e.symm).to_iff.trans (Region.mem hu)

def Agree (U : Region a E) (w : Witness a) (R : ℝ) (x y : ambient a E) :=
  ∀ᶠ i in cofinite, ∀ z ∉ U.zone w R i, raw x i z = raw y i z

lemma agree_iff :
    x⁻¹*y ∈ U.mark ↔ ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧ Agree U w R x y := by
  rw [raw_member]
  constructor
  · rintro ⟨w,R,hr,hR⟩
    refine ⟨w,R,hr,?_⟩
    filter_upwards [hR,raw_mul x⁻¹ y,raw_inv x] with i hi hj hk
    intro z hz
    have e := hi z hz
    rw [hj,Pi.mul_apply,Equiv.Perm.mul_apply,hk,Pi.inv_apply] at e
    exact ((raw x i).symm_apply_eq.mp e).symm
  rintro ⟨w,R,hr,hR⟩
  refine ⟨w,R,hr,?_⟩
  filter_upwards [hR,raw_mul x⁻¹ y,raw_inv x] with i hi hj hk
  intro z hz
  rw [hj,Pi.mul_apply,Equiv.Perm.mul_apply,hk,Pi.inv_apply,← hi z hz]
  exact (raw x i).symm_apply_apply _

lemma Agree.relax {w v : Witness a} {R S : ℝ} (h : Agree U w R x y) (he : v.val ≤ w.val)
    (hr : 0 ≤ R) (hs : R ≤ S) : Agree U v S x y :=
  h.mono (fun i hi z hz => hi z (fun e => hz (U.grow he hr hs i e)))

lemma shared_agreement [Fintype J] {x y : J → ambient a E}
    (h : ∀ j, (x j)⁻¹*y j ∈ U.mark) :
    ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ i in cofinite, ∀ j, ∀ z ∉ U.zone w R i, raw (x j) i z = raw (y j) i z := by
  choose w r hr he using fun j => agree_iff.mp (h j)
  obtain ⟨v,hv⟩ := common Finset.univ w
  obtain ⟨R,hR⟩ := (finite_range r).exists_le
  have e (j : J) := (he j).relax (hv j (Finset.mem_univ _)) (hr j)
    ((hR _ ⟨j,rfl⟩).trans (le_max_right 0 R))
  refine ⟨v,max 0 R,le_max_left ..,?_⟩
  filter_upwards [(eventually_all_finite (finite_univ (α:=J))).mpr (fun j _ => e j)] with i hi
  exact fun j => hi _ (mem_univ j)

section Average
variable [CompleteSpace E]

def Compatible (K : Subgroup (ambient a E)) : Prop :=
  ∀ {n : ℕ} (x y : Fin (n+1) → ambient a E) (t : Choice I n),
    (∀ j, (x j)⁻¹*y j ∈ K) → (average x t)⁻¹ * average y t ∈ K

theorem region_compatible (U : Region a E) : Compatible U.mark := by
  intro n x y t h
  obtain ⟨w,R,hr,he⟩ := shared_agreement h
  apply agree_iff.mpr
  refine ⟨w,R,hr,?_⟩
  filter_upwards [he,average_spec x t,average_spec y t] with i hi hx hy
  intro z hz
  rw [hx,hy]
  exact congrArg (fun v => mix v (t i).val) (funext fun j => hi j z hz)

def Closed (K : Subgroup (ambient a E)) : Prop :=
  ∀ {n : ℕ} (x : Fin (n+1) → ambient a E) (t : Choice I n),
    (∀ j, x j ∈ K) → average x t ∈ K

lemma Compatible.closed {K : Subgroup (ambient a E)} (h : Compatible K) : Closed K := by
  intro n x t hx
  have e := h (fun _ => 1) x t (by simpa using hx)
  rwa [average_const,inv_one,one_mul] at e

theorem compatible_union [Nonempty J] {B : J → Subgroup (ambient a E)}
    (hd : Directed (· ≤ ·) B) (h : ∀ j, Compatible (B j)) : Compatible (⨆ j, B j) := by
  classical
  intro n x y t hx
  let z (l) : (⨆ j, B j : Subgroup (ambient a E)) := ⟨_,hx l⟩
  obtain ⟨j,hj⟩ := cover_list hd (List.ofFn z)
  exact le_iSup B j (h j x y t (fun k => hj _ (List.mem_ofFn.mpr ⟨k,rfl⟩)))

end Average

variable [FiniteDimensional ℝ E]

theorem compatible_shapes [Nonempty J] {B : J → Shape I E} {p : ℕ} (hp : 0 < p)
    (h : ∀ j, (B j).Resolved a p) : Compatible (Shape.combined a B) := by
  have : Nonempty (Shape.Stages a B p) := ⟨Shape.single h (Classical.arbitrary J)⟩
  rw [← Shape.union_stages h]
  intro n x y t h₀
  exact compatible_union (B:=Shape.stage (a:=a) (B:=B) (p:=p)) (Shape.directed hp) (fun s => region_compatible (s.val.solid a)) x y t h₀

end HaefligerThurston.ThinArray.Slit
