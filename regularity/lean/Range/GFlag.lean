import Range.GChart
import Range.PFlagLaws
import FiniteDirect.RecoveryConeMatch

/-!
# Coherent parameter families on strict flags

At each step the new faces are prescribed on the compactum of the first
object. The initial arrows ensure agreement, even when two different
faces change that first object. We retain the identity on every flag
whose arrows are inclusions in the ambient coordinates.
-/
noncomputable section
namespace HTRange.Geo
open FiniteTransport FiniteOrderTools

/-- Spatial realization of the shape category. Only compact restrictions
of the static representatives have to respect composition. -/
structure ArrowData (p n r B : ℕ) where
  K : Shape p B → Set (E n)
  chart : ∀ {s t : Shape p B}, Arrow s t → ChartOn r Unit (K s)
  straight : ∀ {s t : Shape p B} (a : Arrow s t), Straight (chart a)
  maps : ∀ {s t : Shape p B} (a : Arrow s t), Set.MapsTo ((chart a).f ()) (K s) (K t)
  id : ∀ (s : Shape p B) x, x ∈ K s → (chart (Arrow.id s)).f () x = x
  trans : ∀ {s t u : Shape p B} (a : Arrow s t) (b : Arrow t u) x, x ∈ K s →
    (chart (a.trans b)).f () x = (chart b).f () ((chart a).f () x)
  compact : ∀ s, IsCompact (K s)
  dense : ∀ s, K s ⊆ closure (interior (K s))
  cover : ∀ s, Cover (K s)

variable {p n r B h k l q : ℕ} {D : ArrowData p n r B}

def ArrowData.Inclusions (D : ArrowData p n r B) (α : Flag p B h) : Prop :=
  ∀ i j (hij : i ≤ j) x, x ∈ D.K (α.obj i) → (D.chart (α.arrow i j hij)).f () x = x

lemma ArrowData.Inclusions.restrict {α : Flag p B h} (ha : D.Inclusions α)
    (f : Fin (k+1) ↪o Fin (h+1)) : D.Inclusions (α.restrict f) :=
  fun i j e => ha (f i) (f j) (f.monotone e)

/-- Families are total, with the face condition required through degree q.
The final system has q = p. -/
structure Coherent (D : ArrowData p n r B) (q : ℕ := p) where
  F : ∀ {h}, (α : Flag p B h) → ChartOn r (Δ h) (D.K α.first)
  straight : ∀ {h} (α : Flag p B h), Straight (F α)
  constant : ∀ {h} (α : Flag p B h), D.Inclusions α → ∀ t x, (F α).f t x = x
  restrict : ∀ {h k} (_ : h ≤ q) (α : Flag p B h) (f : Fin (k+1) ↪o Fin (h+1))
    (t : Δ k) (x : E n), x ∈ D.K α.first →
      (F α).f (stdSimplex.map f t) x =
        (F (α.restrict f)).f t ((D.chart (α.initial f)).f () x)

theorem Coherent.vertex (C : Coherent D q) (α : Flag p B 0) (t : Δ 0) (x : E n) :
    (C.F α).f t x = x := by
  apply C.constant α _ t x
  intro i j hij y hy
  obtain rfl : i = j := by omega
  rw [α.refl]
  exact D.id _ _ hy

/-- The extension input used by the flag induction. -/
def SimplexExtension (n r : ℕ) : Prop :=
  ∀ {h : ℕ} {K : Set (E n)}, 1 ≤ r → h < n → IsCompact K →
    K ⊆ closure (interior K) → Cover K → ∀ F : Fin (h+1) → ChartOn r (Δ h) K,
    (∀ i, Straight (F i)) →
    (∀ (t : Δ h) (i j : Fin (h+1)), t.val i = 0 → t.val j = 0 →
      Set.EqOn ((F i).f t) ((F j).f t) K) →
    ∃ H : ChartOn r (Δ h) K, Straight H ∧
      ∀ t i, t.val i = 0 → Set.EqOn (H.f t) ((F i).f t) K

private lemma dim_le (f : Fin (k+1) ↪o Fin (h+1)) : k ≤ h := by
  have hc := Fintype.card_le_of_injective f f.injective
  simpa using hc

private lemma top_embedding (f : Fin (h+1) ↪o Fin (h+1)) :
    f = OrderEmbedding.id _ := by
  apply DFunLike.ext
  intro i
  exact congrFun f.strictMono.eq_id i

private lemma through_facet (f : Fin (k+1) ↪o Fin (h+2)) (hk : k < h+1) :
    ∃ (i : Fin (h+2)) (g : Fin (k+1) ↪o Fin (h+1)),
      g.trans i.succAboveOrderEmb = f := by
  have miss : ¬ Function.Surjective f := by
    intro hs
    have hcard := Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_fin] at hcard
    omega
  unfold Function.Surjective at miss
  push Not at miss
  obtain ⟨i,hi⟩ := miss
  choose g hg using fun j => Fin.exists_succAbove_eq (hi j)
  have hmono : StrictMono g := fun a b e => by
    apply (Fin.succAbove_lt_succAbove_iff (p := i)).mp
    rw [hg,hg]
    exact f.strictMono e
  refine ⟨i, OrderEmbedding.ofStrictMono g hmono, ?_⟩
  exact DFunLike.ext _ _ hg

namespace Coherent

/-- Read a subflag in the coordinates of the original initial compactum. -/
private def piece (C : Coherent D q) (α : Flag p B h) (f : Fin (k+1) ↪o Fin (h+1))
    (t : Δ k) (x : E n) : E n :=
  (C.F (α.restrict f)).f t ((D.chart (α.initial f)).f () x)

private lemma piece_comp (C : Coherent D q) (hk : k ≤ q) (α : Flag p B h)
    (f : Fin (k+1) ↪o Fin (h+1)) (g : Fin (l+1) ↪o Fin (k+1))
    (t : Δ l) (x : E n) (hx : x ∈ D.K α.first) :
    C.piece α f (stdSimplex.map g t) x = C.piece α (g.trans f) t x := by
  unfold piece
  rw [C.restrict hk (α.restrict f) g t _ (D.maps (α.initial f) hx),
    ← D.trans (α.initial f) ((α.restrict f).initial g) x hx, α.initial_trans]
  rfl

private lemma boundary_eq (C : Coherent D h) (α : Flag p B (h+1))
    (i j : Fin (h+2)) (a b : Δ h) (e : Hur.insert i a = Hur.insert j b)
    (x : E n) (hx : x ∈ D.K α.first) :
    C.piece α i.succAboveOrderEmb a x = C.piece α j.succAboveOrderEmb b x := by
  by_cases he : j = i
  · subst j
    rw [Hur.insert_injective i e]
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq he
  have hv : a.val v = 0 := by
    rw [← Hur.insert_other i a v,e,Hur.insert_zero]
  cases h with
  | zero => exact (Hur.rim_empty a ⟨v,hv⟩).elim
  | succ k =>
    obtain ⟨w,rfl⟩ := Hur.insert_of_zero v a hv
    have eb : b = Hur.insert (v.predAbove i) w :=
      Hur.insert_injective (i.succAbove v) (e.symm.trans (Hur.insert_swap i v w).symm)
    subst b
    have hi := C.piece_comp le_rfl α i.succAboveOrderEmb v.succAboveOrderEmb w x hx
    have hj := C.piece_comp le_rfl α (i.succAbove v).succAboveOrderEmb
      (v.predAbove i).succAboveOrderEmb w x hx
    have order : v.succAboveOrderEmb.trans i.succAboveOrderEmb =
        (v.predAbove i).succAboveOrderEmb.trans (i.succAbove v).succAboveOrderEmb :=
      DFunLike.ext _ _ fun l => (Fin.succAbove_succAbove_succAbove_predAbove i v l).symm
    rw [order] at hi
    exact hi.trans hj.symm

private lemma facets (C : Coherent D h) (hr : 1 ≤ r) (α : Flag p B (h+1)) :
    ∃ F : Fin (h+2) → ChartOn r (Δ (h+1)) (D.K α.first), (∀ i, Straight (F i)) ∧
      ∀ i (t : Δ h) x, (F i).f (Hur.insert i t) x = C.piece α i.succAboveOrderEmb t x := by
  choose d hd using fun i : Fin (h+2) => FiniteDirect.Recovery.face_retraction i
  let F (i : Fin (h+2)) := comp hr (precomp (C.F (α.face i)) (d i) (hd i).1)
    (D.chart (α.front i)) (D.maps (α.front i))
  refine ⟨F, ?_, ?_⟩
  · intro i
    exact straight_comp hr (straight_precomp (C.straight _) (d i) (hd i).1)
      (D.straight _) (D.maps _)
  · intro i t x
    change (C.F (α.face i)).f (d i (Hur.insert i t)) ((D.chart (α.front i)).f () x) = _
    rw [(hd i).2 t]
    rfl

private lemma next_facets (C : Coherent D h) (hr : 1 ≤ r) (hh : h+1 < n)
    (fill : SimplexExtension n r) (α : Flag p B (h+1)) :
    ∃ H : ChartOn r (Δ (h+1)) (D.K α.first), Straight H ∧
      (D.Inclusions α → ∀ t x, H.f t x = x) ∧
      ∀ i (t : Δ h) x, x ∈ D.K α.first →
        H.f (Hur.insert i t) x = C.piece α i.succAboveOrderEmb t x := by
  by_cases inc : D.Inclusions α
  · refine ⟨identity r _ _, straight_identity _ _ _, fun _ _ _ => rfl, ?_⟩
    intro i t x hx
    unfold piece
    rw [C.constant _ (inc.restrict _)]
    exact (inc 0 (i.succAbove 0) (Fin.zero_le _) x hx).symm
  obtain ⟨F,hs,he⟩ := C.facets hr α
  have agree (t : Δ (h+1)) (i j : Fin (h+2)) (hi : t.val i = 0) (hj : t.val j = 0) :
      Set.EqOn ((F i).f t) ((F j).f t) (D.K α.first) := by
    obtain ⟨a,ha⟩ := Hur.insert_of_zero i t hi
    obtain ⟨b,hb⟩ := Hur.insert_of_zero j t hj
    intro x hx
    calc
      _ = C.piece α i.succAboveOrderEmb a x := by rw [← ha,he]
      _ = C.piece α j.succAboveOrderEmb b x :=
        C.boundary_eq α i j a b (ha.trans hb.symm) x hx
      _ = _ := by rw [← hb,he]
  obtain ⟨H,hH,face⟩ := fill hr hh (D.compact α.first) (D.dense α.first)
    (D.cover α.first) F hs agree
  exact ⟨H,hH,fun e => (inc e).elim,fun i t x hx =>
    (face _ i (Hur.insert_zero i t) hx).trans (he i t x)⟩

private lemma next_chart (C : Coherent D h) (hr : 1 ≤ r) (hh : h+1 < n)
    (fill : SimplexExtension n r) (α : Flag p B (h+1)) :
    ∃ H : ChartOn r (Δ (h+1)) (D.K α.first), Straight H ∧
      (D.Inclusions α → ∀ t x, H.f t x = x) ∧
      ∀ k, k < h+1 → ∀ (f : Fin (k+1) ↪o Fin (h+2)) (t : Δ k) x, x ∈ D.K α.first →
        H.f (stdSimplex.map f t) x = C.piece α f t x := by
  obtain ⟨H,hH,hc,faces⟩ := C.next_facets hr hh fill α
  refine ⟨H,hH,hc,?_⟩
  intro k hk f t x hx
  obtain ⟨i,g,rfl⟩ := through_facet f hk
  have eq : stdSimplex.map (g.trans i.succAboveOrderEmb) t =
      Hur.insert i (stdSimplex.map g t) := (stdSimplex.map_comp_apply g i.succAbove t).symm
  rw [eq,faces i _ x hx]
  exact C.piece_comp le_rfl α i.succAboveOrderEmb g t x hx

private def start (D : ArrowData p n r B) : Coherent D 0 where
  F _ := identity r _ _
  straight _ := straight_identity r _ _
  constant _ _ _ _ := rfl
  restrict := by
    intro h k hh α f t x hx
    have hle := dim_le f
    have eq : k = h := by omega
    subst k
    rw [top_embedding f]
    change x = (D.chart (α.arrow 0 0 le_rfl)).f () x
    rw [α.refl, D.id _ x hx]

private lemma step (C : Coherent D q) (hr : 1 ≤ r) (hq : q+1 < n)
    (fill : SimplexExtension n r) : Nonempty (Coherent D (q+1)) := by
  have choices (h : ℕ) (α : Flag p B h) :
      ∃ H : ChartOn r (Δ h) (D.K α.first), Straight H ∧
        (D.Inclusions α → ∀ t x, H.f t x = x) ∧ (h ≤ q → H = C.F α) ∧
        (h = q+1 → ∀ k, k < h → ∀ (f : Fin (k+1) ↪o Fin (h+1)) (t : Δ k) x,
          x ∈ D.K α.first → H.f (stdSimplex.map f t) x = C.piece α f t x) := by
    by_cases e : h = q+1
    · subst h
      obtain ⟨H,hH,hc,hf⟩ := C.next_chart hr hq fill α
      exact ⟨H,hH,hc,fun le => (Nat.not_succ_le_self q le).elim,fun _ => hf⟩
    exact ⟨C.F α,C.straight α,C.constant α,fun _ => rfl,fun eq => (e eq).elim⟩
  choose U hU using choices
  refine ⟨⟨fun {h} α => U h α, fun α => (hU _ α).1,
    fun α => (hU _ α).2.1, ?_⟩⟩
  intro h k hh α f t x hx
  rcases (dim_le f).eq_or_lt with eq | hk
  · subst k
    rw [top_embedding f]
    change (U h α).f (stdSimplex.map id t) x =
      (U h α).f t ((D.chart (α.arrow 0 0 le_rfl)).f () x)
    rw [stdSimplex.map_id_apply, α.refl, D.id _ x hx]
  rw [(hU k (α.restrict f)).2.2.1 (by omega)]
  rcases hh.eq_or_lt with e | he
  · exact (hU h α).2.2.2 e k hk f t x hx
  · have hle := Nat.le_of_lt_succ he
    rw [(hU h α).2.2.1 hle]
    exact C.restrict hle α f t x hx

private lemma build (D : ArrowData p n r B) (hr : 1 ≤ r) (fill : SimplexExtension n r)
    (q : ℕ) (hq : q < n) : Nonempty (Coherent D q) := by
  induction q with
  | zero => exact ⟨start D⟩
  | succ q ih =>
    obtain ⟨C⟩ := ih (Nat.lt_of_succ_lt hq)
    exact C.step hr hq fill

end Coherent

/-- Coherent choices through every height used by the strict flags. -/
theorem coherent_of_extend (D : ArrowData p n r B) (hr : 1 ≤ r) (hp : p < n)
    (fill : SimplexExtension n r) : Nonempty (Coherent D) :=
  Coherent.build D hr fill p hp

end HTRange.Geo
