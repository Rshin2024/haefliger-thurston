import FourierMixBounds
/-!
# Double precision of the actual mixed word

At the second comparison the full old nominal box becomes the starting
effective box. The earlier estimates apply directly after zero padding.
For either fine or coarse input diameter the same interpolation then
retains the entire time exponent in the order-one gauge.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Radius}
  {n k j K M l i D p m : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {g : Lifts ι} {f : Bool} {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}

def band (ι : Type) [Fintype ι] [Nonempty ι] (H : Radius) (n : ℕ) :=
  nominal (box ι H).val (Upgrade.order n 1+2)

def error (s : Schedule ι H n) (k K : ℕ) :=
  Upgrade.tail (broad s k) (next ι (Upgrade.order n 1) 0 K)

def compare (s : Schedule ι H n) (k K : ℕ) :=
  Upgrade.price ι 1 (band ι H n) (height s k K 1 s.R) (s.bound k) (error s k K)

lemma compare_cost (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n k K : ℕ) :
    Cost (Upgrade.params ι n) (fun p => compare p.2 k K) := by
  let u := Upgrade.params ι n
  have R := Cost.allowance u
  have H := (Cost.const u (zero_le_one.trans (factor_one ι))).mul (Cost.radius u)
  have L := H.nominal (Upgrade.order n 1+2)
  have A := (Cost.const u (Tame.fee_nn (by norm_num : (0:ℝ)≤3) 1 K)).mul
    (R.add (Upgrade.size_cost ι n k 2))
  have B := R.pow (Fourier.exponent ι n ^ k)
  have E := (R.pow (enlargeBy ι n k)).pow
    (Fourier.exponent ι (Upgrade.order n 1) ^ next ι (Upgrade.order n 1) 0 K)
  exact Upgrade.price_cost 1 L A B (E.add (E.pow (uniform_tail ι (Upgrade.order n 1)).choose))

def power (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n k K : ℕ) :=
  (compare_cost ι n k K).bound.choose

lemma compare_le (s : Schedule ι H n) (k K : ℕ) : compare s k K ≤ s.R^power ι n k K :=
  (compare_cost ι n k K).bound.choose_spec ⟨H,s⟩

theorem Word.double (u : Word s U k K g) (a : Account X i U K)
    (b : Mesh X i s) (e : accuracy X i ≤ s.t^((n+2)*2))
    (h : s.t*s.R^broadCost ι n k K ≤ 1)
    (q : Near (rate s f*s.bound k) (action g) id) :
    ∃ F, Cube (band ι H n) F ∧ Near ((rate s f)^2*error s k K)
      (AffinePlot.Sheets.displacement g) F := by
  let d := broad s k
  let m := Upgrade.order n 1
  let j := next ι m 0 K
  have hv : Near (d.t*d.bound 0) (action g) id := by
    rw [d.bound_zero]
    exact q.mono (mul_le_mul (rate_le s f) (broad_large s k) (s.nn _) s.pos.le)
  obtain ⟨J,hJ⟩ := (u.expand (is_wide s k)).witness a (broad_mesh b e k)
    (broad_fit s k) (broad_live h) hv
  obtain ⟨F,hF,hv⟩ := (uniform_tail ι m).choose_spec _ _ _ _ (d.range j) _ _ hJ
  have hr : s.t^(n+2) ≤ rate s f := by
    unfold rate;split
    · exact le_rfl
    · exact pow_le_of_le_one s.pos.le s.unit (by omega)
  have hh : d.t^(m+2) ≤ (rate s f)^2 := by
    rw [show m+2=(n+2)*2 from Upgrade.order_eq n 1,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg s.pos.le _) hr _
  exact ⟨_,hF,hv.mono (mul_le_mul_of_nonneg_right hh (Upgrade.tail_nn d j))⟩

theorem Word.first (u : Word s U k K g) (a : Account X i U K)
    (b : Mesh X i s) (e : accuracy X i ≤ s.t^((n+2)*2))
    (h : s.t*s.R^broadCost ι n k K ≤ 1)
    (live : s.Live k) (v : ∀ f∈U, torusGauge f 1 ≤ 3 ∧ torusGauge f 2 ≤ s.R)
    (q : Near (rate s f*s.bound k) (action g) id) :
    torusGauge g 1 ≤ rate s f*s.R^power ι n k K := by
  obtain ⟨F,hF,hv⟩ := u.double a b e h q
  have hy := u.height (r:=1) live (by linarith [s.limits.large] : 0≤s.R) v
  have h₀ := rate_pos s f
  apply le_trans _ (mul_le_mul_of_nonneg_left (compare_le s k K) h₀.le)
  exact torusGauge_le (Upgrade.sharpen h₀ ((rate_le s f).trans s.unit)
    (nom_one (box ι H).property (show 2≤Upgrade.order n 1+2 by omega))
    (Upgrade.tail_nn _ _) (regular g) ((Tame.size g _).mono le_rfl hy) q.small hF hv)

end HaefligerThurston.Fourier.Tower.Mix
