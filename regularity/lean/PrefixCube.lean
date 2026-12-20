import PrefixTorusStability
/-!
# Real cubic Fourier truncation on periodic vector fields

The operator is defined even for unbounded inputs. Its estimates will
only be used on continuous differences bounded in the supremum norm.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℝ} {F G : Field ι}

abbrev Table (ι : Type) := ι → (ι → ℤ) → ℂ

def col (F : Field ι) (i : ι) := cproj i ∘ F

def modes (F : Field ι) (i : ι) := coeff (col F i)

def RealTable (a : Table ι) : Prop := ∀ i k, conj (a i k) = a i (-k)

def synth (L : ℝ) (a : Table ι) (x : Space ι) : Space ι :=
  WithLp.toLp 2 (fun i => (Blend.polyChar (box ι L) (a i) x).re)

def select (L : ℝ) (F : Field ι) := synth L (modes F)

structure Cube (L : ℝ) (F : Field ι) : Prop extends Regular F where
  vanish : ∀ i k, L < ‖k‖ → modes F i k = 0

omit [DecidableEq ι] in
lemma col_apply (F : Field ι) (i : ι) (x : Space ι) : col F i x = (F x i:ℂ) := rfl

omit [DecidableEq ι] in
lemma col_cont (hf : Continuous F) (i : ι) : Continuous (col F i) :=
  (cproj i).continuous.comp hf

omit [DecidableEq ι] in
lemma col_per (hf : Regular F) (i : ι) : Periodic (standard ι) (col F i) :=
  fun a x => congrArg (cproj i) (hf.per a x)

omit [DecidableEq ι] in
lemma modes_real (F : Field ι) : RealTable (modes F) := by
  intro i k
  exact Blend.coeff_conj (f:=col F i) (fun x => Complex.conj_ofReal _) k

lemma box_iff (hl : 0 ≤ L) {k : ι → ℤ} : k ∈ box ι L ↔ ‖k‖ ≤ L := by
  rw [pi_norm_le_iff_of_nonneg hl]
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc,←abs_le]
  simp only [Int.le_floor,Int.cast_abs,Int.norm_eq_abs]

lemma box_neg {k : ι → ℤ} : -k ∈ box ι L ↔ k ∈ box ι L := by
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc,←abs_le,Pi.neg_apply,abs_neg]

lemma col_synth {a : Table ι} (ha : RealTable a) (L : ℝ) (i : ι) :
    col (synth L a) i = Blend.polyChar (box ι L) (a i) := by
  funext x
  let z := Blend.polyChar (box ι L) (a i) x
  have e : conj z = z := by
    unfold z Blend.polyChar
    rw [map_sum]
    apply Finset.sum_bij (fun k _ => -k)
    · exact fun _ h => box_neg.mpr h
    · exact fun _ _ _ _ h => neg_injective h
    · exact fun k h => ⟨-k,box_neg.mpr h,neg_neg _⟩
    · intro k _
      rw [map_mul,ha i k,neg_freq,Blend.char_neg]
  change (z.re:ℂ) = z
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp e
  rw [hr,Complex.ofReal_re]

lemma modes_synth {a : Table ι} (ha : RealTable a) (L : ℝ) (i : ι) (k : ι → ℤ) :
    modes (synth L a) i k = if k ∈ box ι L then a i k else 0 := by
  rw [modes,col_synth ha,Blend.coeff_poly]

lemma synth_regular (L : ℝ) (a : Table ι) : Regular (synth L a) := by
  constructor
  · rw [contDiff_euclidean]
    intro i
    have e : ContDiff ℝ ∞ (Blend.polyChar (box ι L) (a i)) :=
      ContDiff.sum fun _ _ => contDiff_const.mul (char_smooth _)
    exact Complex.reCLM.contDiff.comp e
  · intro v x
    ext i
    exact congrArg Complex.re (sum_congr rfl (s₁:=box ι L)
      (f:=fun k => a i k * char (freq k) (v.val+x))
      (g:=fun k => a i k * char (freq k) x) fun k _ => by rw [(freq_dual k).per v])

lemma synth_cube (hl : 0 ≤ L) {a : Table ι} (ha : RealTable a) : Cube L (synth L a) := by
  refine ⟨synth_regular L a,fun i k hk => ?_⟩
  rw [modes_synth ha,ite_eq_right (mt (box_iff hl).mp hk.not_ge)]

lemma select_cube (hl : 0 ≤ L) (F : Field ι) : Cube L (select L F) :=
  synth_cube hl (modes_real F)

lemma Regular.ext (h : Regular F) (g : Regular G) (e : ∀ i k, modes F i k = modes G i k) :
    F = G := by
  funext x
  ext i
  have eq := coeff_unique (col_cont h.smooth.continuous i) (col_cont g.smooth.continuous i)
    (col_per h i) (col_per g i) (e i)
  exact Complex.ofReal_injective (congrFun eq x)

lemma Cube.fix (h : Cube L F) (hl : 0 ≤ L) : select L F = F := by
  apply (select_cube hl F).toRegular.ext h.toRegular
  intro i k
  rw [select,modes_synth (modes_real F)]
  split
  · rfl
  · rename_i hk
    exact (h.vanish i k (lt_of_not_ge (mt (box_iff hl).mpr hk))).symm

lemma Cube.expansion (h : Cube L F) (hl : 0 ≤ L) (i : ι) :
    col F i = Blend.polyChar (box ι L) (modes F i) := by
  have e := col_synth (modes_real F) L i
  change col (select L F) i = _ at e
  rwa [h.fix hl] at e

end HaefligerThurston.Prefix.Torus
