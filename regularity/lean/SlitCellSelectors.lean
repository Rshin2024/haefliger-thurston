import SlitCellBounds

/-!
# Literal support tests for disconnected cells on the entire simplex
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Cells
open Rapid Set Filter Real AffinePlot Placement.Linear Tail
open ThinArray.Sheet (E slab)

variable {I D J P K Q H O W : Type} [Fintype J] [DecidableEq J] [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {a : Weight I} {L : I → J → ℝ} {n p : ℕ}
  (R : Cells I K J) (B : H → Coordinates I (E D J P) (ℝ × Q)) (j : H)

def Relation (s : Finset H) (x y : (R.model a D P L).Plot n) :=
  ∃ f g : I → Point n → E D J P → E D J P,
    Represents (fun t => (x.val t).val) f ∧ Represents (fun t => (y.val t).val) g ∧
    ∃ (w : Witness a) (T δ : ℝ), 0 ≤ T ∧ 0 < δ ∧
      ∀ᶠ i in cofinite, ∀ t, ∀ z ∉ R.allowed B j s w T δ i, f i t z = g i t z

lemma relation_iff (h : R.Bounded) (hc : R.Centered B) (s : Finset H)
    (x y : (R.model a D P L).Plot n) :
    Physical ((R.layers B j a).patch s).area x y ↔ R.Relation B j s x y := by
  constructor
  · rintro ⟨f,g,hf,hg,w,r,hr,he⟩
    exact ⟨f,g,hf,hg,w,r+1,R.floor*exp (-r),by positivity,mul_pos R.positive (exp_pos _),
      he.mono (fun i hi t z hz => hi t _ (fun e => hz (R.inner B j h hc s w hr i e)))⟩
  rintro ⟨f,g,hf,hg,w,T,δ,ht,hd,he⟩
  obtain ⟨r,hr,hu⟩ := R.outer B j h hc s w ht hd
  exact ⟨f,g,hf,hg,w,r,hr,he.mono fun i hi t z hz => hi t _ (fun e => hz (hu i e))⟩

lemma relative_iff (h : R.Bounded) (hc : R.Centered B) {z : (R.model a D P L).model.A} :
    z ∈ (R.compactTest B j a L).fit n ↔
      ∃ s, z ∈ pairs (R.model a D P L).model n (R.Relation B j s) := by
  rw [compactTest,Layers.relative_iff]
  apply exists_congr
  intro s
  have e : (Physical ((R.layers B j a).patch s).area : (R.model a D P L).Plot n →
      (R.model a D P L).Plot n → Prop) = R.Relation B j s :=
    funext fun x => funext fun y => propext (R.relation_iff B j h hc s x y)
  rw [e]

variable [FiniteDimensional ℝ Q]

theorem spectator (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l) (a : Weight I)
    (f : O → J) (hp : 0 < p) (low : Family.Low I Q p) (hn : n < p)
    (z : W →₀ (R.model a D P L).model.A)
    (hz : ∀ k, z k ∈ (R.compactTest B j a L).C.cycles n) :
    ∃ w : W →₀ (R.model a D P L).model.A,
      (∀ k, w k ∈ (R.compactTest B j a L).fit (n+1) ∧
        (R.model a D P L).model.d (w k) = z k) ∧
      (∀ k, z k = 0 → w k = 0) ∧
      ∀ k c l, (sheetMap (R.model a D P L) (fun i => slab D P (f k) (L i (f k)))).linear
        (Discrete.row c z l) = 0 →
          (sheetMap (R.model a D P L) (fun i => slab D P (f k) (L i (f k)))).linear
            (Discrete.row c w l) = 0 :=
  Layers.spectator _ _ (R.within B j a L) (R.inside B j (R.contained h D P hL f) a)
    hp (R.resolve B j a hp low) hn z hz

end HaefligerThurston.ThinArray.Slit.Cells
