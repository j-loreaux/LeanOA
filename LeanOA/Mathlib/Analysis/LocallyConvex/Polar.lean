module

public import Mathlib.Analysis.LocallyConvex.Polar
public import LeanOA.IsWeak
public import LeanOA.Mathlib.Topology.Algebra.Module.WeakBilin

@[expose] public section

open scoped Pointwise
open WeakBilin

namespace LinearMap

section NormedRing

variable {𝕜 E F : Type*} [NormedCommRing 𝕜] [AddCommMonoid E] [AddCommMonoid F]
  [Module 𝕜 E] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)

variable {B} in
/-- For a bilinear form `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`, if the topology on `F` is stronger than the weak
topology induced by `B.flip` (i.e., for each `x : E`, `B x` is continuous), then the polar (under
`B`) of any set `s : Set E` is closed.

See also `LinearMap.isClosed_polar`. -/
theorem isClosed_polar_of_continuous [TopologicalSpace F] (hB : ∀ x, Continuous (B x))
    (s : Set E) : IsClosed (B.polar s) := by
  rw [polar_eq_biInter_preimage]
  exact isClosed_biInter fun x _ ↦ Metric.isClosed_closedBall.preimage (hB x)

/-- For a bilinear form `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`, if `B.flip` induces a compatible dual system,
then the polar (under `B`) of any set `s : Set E` is closed.

See also `LinearMap.isClosed_polar_of_continuous`. -/
theorem isClosed_polar [TopologicalSpace F] [B.flip.IsCompatibleDual] (s : Set E) :
    IsClosed (B.polar s) :=
  isClosed_polar_of_continuous (IsCompatibleDual.continuous_eval B.flip) s

end NormedRing

variable {𝕜 E F E' F' : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup E'] [Module 𝕜 E']
    [AddCommGroup F'] [Module 𝕜 F']
    [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)

-- we should generalize this to `IsScalarTower`.
lemma polar_smul (s : Set E) (c : 𝕜) (hc : c ≠ 0) : B.polar (c • s) = c⁻¹ • B.polar s := by
  ext x
  lift c to 𝕜ˣ using IsUnit.mk0 c hc
  simp [polar, Set.mem_smul_set]
  simp [← Units.smul_def, smul_eq_iff_eq_inv_smul, ← Units.val_inv_eq_inv_val]
  simp [Units.smul_def]
  -- clean up later.

lemma smul_mem_polar_iff (s : Set E) (c : 𝕜) (hc : c ≠ 0) (y : F) :
    c • y ∈ B.polar s ↔ ∀ x ∈ s, ‖B x y‖ ≤ ‖c‖⁻¹ := by
  simp only [polar_mem_iff, map_smul, smul_eq_mul, norm_mul]
  congr! 2 with x hx
  rw [← inv_inv ‖c‖, inv_mul_le_one₀ (by simpa), inv_inv]

end LinearMap
