import Orbit.AInput

/-! The finite test property survives every further strictly increasing extraction. -/
namespace HTOrbit

theorem experiment_subseq {d : Shape} {f : Fin d.p → Maps d} (h : Experiment f)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Experiment (fun i => f i ∘ φ) :=
  fun N hN => h (φ ∘ N) (hφ.tendsto_atTop.comp hN)

end HTOrbit
