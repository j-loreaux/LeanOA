/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Analysis.LocallyConvex.Polar
public import LeanOA.Mathlib.Analysis.LocallyConvex.Bipolar
public import LeanOA.Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-! # Annihilators as polars of submodules

Given a bilinear form `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`, the orthogonal complement `orthogonalBilin B W` of a
submodule `W` of `E` is the submodule of `F` consisting of those `y` for which `B x y = 0` for all
`x ∈ W`. Over a nontrivially normed field, this is the polar `B.polar W` of `W` (see
`Submodule.coe_orthogonalBilin_eq_polar`). It plays the role of the *annihilator* of `W`, while
`orthogonalBilin B.flip Φ` plays the role of the *coannihilator* of a submodule `Φ` of `F`.

This file develops the topological properties of `Submodule.orthogonalBilin`, culminating in the
bipolar theorem for submodules.

The usual annihilators in the (weak or strong) dual are recovered by specializing `B`:
* `(topDualPairing 𝕜 E).flip : E →ₗ[𝕜] StrongDual 𝕜 E →ₗ[𝕜] 𝕜` for the annihilator in the strong
  dual of a submodule of `E`; this satisfies `LinearMap.IsCompatibleDual` (see
  `topDualPairing_flip_isCompatibleDual`).
* `weakDualPairing 𝕜 E : WeakDual 𝕜 E →ₗ[𝕜] E →ₗ[𝕜] 𝕜` for the coannihilator of a submodule of the
  weak dual; this satisfies `LinearMap.IsWeak`.

## Main statements

* `Submodule.isClosed_orthogonalBilin_of_continuous`: the orthogonal complement of a submodule is
  closed when each `B x` is continuous.
* `LinearMap.IsWeak.orthogonalBilin_flip_orthogonalBilin`: if `E` carries the weak topology induced
  by `B`, then the bipolar of a submodule `W` of `E` is its closure.
* `LinearMap.IsCompatibleDual.orthogonalBilin_flip_orthogonalBilin`: if `E` is a locally convex
  space whose topology is compatible with `B`, then the bipolar of a submodule `W` of `E` is its
  closure.
-/

@[expose] public section

open Submodule

variable {𝕜 E F : Type*}

namespace Submodule

open scoped ComplexOrder

/-- Submodules are absolutely convex. -/
protected theorem absConvex [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E] (W : Submodule 𝕜 E) :
    AbsConvex 𝕜 (W : Set E) :=
  ⟨fun a _ ↦ Set.smul_set_subset_iff.mpr fun _ hx ↦ W.smul_mem a hx, W.convex⟩

theorem closedAbsConvexHull_eq_topologicalClosure [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul 𝕜 E] (W : Submodule 𝕜 E) :
    closedAbsConvexHull 𝕜 (W : Set E) = W.topologicalClosure :=
  subset_antisymm
    (closedAbsConvexHull_min (W.topologicalClosure_coe ▸ subset_closure)
      W.topologicalClosure.absConvex W.isClosed_topologicalClosure)
    (W.topologicalClosure_coe ▸ closure_subset_closedAbsConvexHull)

/-- Over a nontrivially normed field, the orthogonal complement of a submodule with respect to `B`
is its polar. -/
theorem coe_orthogonalBilin_eq_polar [NontriviallyNormedField 𝕜] [AddCommMonoid E]
    [AddCommMonoid F] [Module 𝕜 E] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (W : Submodule 𝕜 E) :
    (orthogonalBilin B W : Set F) = B.polar W :=
  (B.polar_subMulAction W).symm

section Topology

variable {R M : Type*} [CommSemiring R] [AddCommMonoid E] [AddCommMonoid F] [AddCommMonoid M]
  [Module R E] [Module R F] [Module R M] [TopologicalSpace M] [T1Space M]
  {B : E →ₗ[R] F →ₗ[R] M}

section F

variable [TopologicalSpace F]

/-- The orthogonal complement of a submodule is closed if each `B x` is continuous. -/
theorem isClosed_orthogonalBilin_of_continuous (hB : ∀ x, Continuous (B x)) (W : Submodule R E) :
    IsClosed (orthogonalBilin B W : Set F) := by
  simp only [orthogonalBilin_eq_biInf, coe_iInf]
  exact isClosed_biInter fun x _ ↦ isClosed_singleton.preimage (hB x)

variable [ContinuousAdd F] [ContinuousConstSMul R F]

theorem topologicalClosure_le_orthogonalBilin (hB : ∀ x, Continuous (B x)) {W : Submodule R E}
    {Φ : Submodule R F} (h : Φ ≤ orthogonalBilin B W) :
    Φ.topologicalClosure ≤ orthogonalBilin B W :=
  Φ.topologicalClosure_minimal h (isClosed_orthogonalBilin_of_continuous hB W)

end F

section E

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul R E]

@[simp]
theorem orthogonalBilin_topologicalClosure (hB : ∀ y, Continuous (B.flip y)) (W : Submodule R E) :
    orthogonalBilin B W.topologicalClosure = orthogonalBilin B W :=
  le_antisymm (orthogonalBilin_le W.le_topologicalClosure) <| by
    rw [← le_orthogonalBilin_flip_iff_le_orthogonalBilin]
    exact topologicalClosure_le_orthogonalBilin hB le_orthogonalBilin_flip_orthogonalBilin

end E

end Topology

end Submodule

/-- The canonical pairing of `E` with its strong dual is compatible with the topology on `E`. -/
instance topDualPairing_flip_isCompatibleDual [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] : (topDualPairing 𝕜 E).flip.IsCompatibleDual :=
  (LinearEquiv.refl 𝕜 (StrongDual 𝕜 E)).IsCompatibleDual _ rfl

/-- The subspace of `E` on which every functional in `N` vanishes is closed. This is an instance
so that, e.g., the quotient by it is a normed space when `E` is. -/
instance isClosed_orthogonalBilin_topDualPairing [NontriviallyNormedField 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [TopologicalSpace E] (N : Submodule 𝕜 (StrongDual 𝕜 E)) :
    IsClosed (orthogonalBilin (topDualPairing 𝕜 E) N : Set E) :=
  isClosed_orthogonalBilin_of_continuous (fun φ ↦ φ.continuous) N

namespace LinearMap

/-- The orthogonal complement of a submodule is closed in the weak topology induced by `B.flip`. -/
theorem isClosed_orthogonalBilin [CommSemiring 𝕜] [TopologicalSpace 𝕜] [T1Space 𝕜]
    [AddCommMonoid E] [AddCommMonoid F] [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [B.flip.IsWeak] (W : Submodule 𝕜 E) :
    IsClosed (orthogonalBilin B W : Set F) :=
  isClosed_orthogonalBilin_of_continuous (IsWeak.continuous_eval B.flip) W

/-! ### Topologies compatible with `B` -/

namespace IsCompatibleDual

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [hB : B.IsCompatibleDual]

/-- If the topology on `E` is compatible with `B`, then `orthogonalBilin B.flip Φ` is closed. -/
theorem isClosed_orthogonalBilin_flip (Φ : Submodule 𝕜 F) :
    IsClosed (orthogonalBilin B.flip Φ : Set E) :=
  isClosed_orthogonalBilin_of_continuous (IsCompatibleDual.continuous B) Φ

theorem separatingRight : B.SeparatingRight :=
  separatingRight_iff_flip_ker_eq_bot.mpr <| ker_eq_bot.mpr hB.injective

variable [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]

@[simp]
theorem orthogonalBilin_topologicalClosure (W : Submodule 𝕜 E) :
    orthogonalBilin B W.topologicalClosure = orthogonalBilin B W :=
  Submodule.orthogonalBilin_topologicalClosure (IsCompatibleDual.continuous B) W

end NontriviallyNormedField

section RCLike

variable [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [B.IsCompatibleDual]

/-- If `E` is a locally convex space whose topology is compatible with `B`, then the bipolar of a
submodule is its closure. -/
theorem orthogonalBilin_flip_orthogonalBilin (W : Submodule 𝕜 E) :
    orthogonalBilin B.flip (orthogonalBilin B W) = W.topologicalClosure :=
  SetLike.coe_injective <| by
    rw [coe_orthogonalBilin_eq_polar, coe_orthogonalBilin_eq_polar,
      IsCompatibleDual.flip_polar_polar B (s := W) ⟨0, W.zero_mem⟩,
      W.closedAbsConvexHull_eq_topologicalClosure]

theorem orthogonalBilin_flip_orthogonalBilin_of_isClosed {W : Submodule 𝕜 E}
    (hW : IsClosed (W : Set E)) : orthogonalBilin B.flip (orthogonalBilin B W) = W := by
  rw [orthogonalBilin_flip_orthogonalBilin, hW.submodule_topologicalClosure_eq]

theorem forall_mem_orthogonalBilin_apply_eq_zero_iff (W : Submodule 𝕜 E) (x : E) :
    (∀ y ∈ orthogonalBilin B W, B x y = 0) ↔ x ∈ W.topologicalClosure := by
  rw [← orthogonalBilin_flip_orthogonalBilin B, mem_orthogonalBilin]
  rfl

theorem orthogonalBilin_le_orthogonalBilin_iff {W W' : Submodule 𝕜 E} :
    orthogonalBilin B W ≤ orthogonalBilin B W' ↔ W' ≤ W.topologicalClosure := by
  rw [← le_orthogonalBilin_flip_iff_le_orthogonalBilin, orthogonalBilin_flip_orthogonalBilin]

theorem orthogonalBilin_inj {W W' : Submodule 𝕜 E} :
    orthogonalBilin B W = orthogonalBilin B W' ↔
      W.topologicalClosure = W'.topologicalClosure := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp_rw [← orthogonalBilin_flip_orthogonalBilin B, h]
  · rw [← orthogonalBilin_topologicalClosure B W, h, orthogonalBilin_topologicalClosure]

@[simp]
theorem orthogonalBilin_eq_bot_iff {W : Submodule 𝕜 E} :
    orthogonalBilin B W = ⊥ ↔ Dense (W : Set E) := by
  rw [← (separatingRight B).orthogonalBilin_top, orthogonalBilin_inj,
    dense_iff_topologicalClosure_eq_top, top_unique (⊤ : Submodule 𝕜 E).le_topologicalClosure]

theorem orthogonalBilin_inf {U V : Submodule 𝕜 E} (hU : IsClosed (U : Set E))
    (hV : IsClosed (V : Set E)) :
    orthogonalBilin B (U ⊓ V) =
      orthogonalBilin B (orthogonalBilin B.flip (orthogonalBilin B U ⊔ orthogonalBilin B V)) := by
  rw [orthogonalBilin_sup, orthogonalBilin_flip_orthogonalBilin_of_isClosed B hU,
    orthogonalBilin_flip_orthogonalBilin_of_isClosed B hV]

theorem orthogonalBilin_iInf {ι : Sort*} {U : ι → Submodule 𝕜 E}
    (hU : ∀ i, IsClosed (U i : Set E)) :
    orthogonalBilin B (⨅ i, U i) =
      orthogonalBilin B (orthogonalBilin B.flip (⨆ i, orthogonalBilin B (U i))) := by
  simp_rw [orthogonalBilin_iSup, orthogonalBilin_flip_orthogonalBilin_of_isClosed B (hU _)]

end RCLike

end IsCompatibleDual

/-! ### The weak topology induced by `B` -/

namespace IsWeak

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [B.IsWeak]

/-- If `E` carries the weak topology induced by `B`, then `orthogonalBilin B.flip Φ` is closed. -/
theorem isClosed_orthogonalBilin_flip (Φ : Submodule 𝕜 F) :
    IsClosed (orthogonalBilin B.flip Φ : Set E) :=
  B.flip.isClosed_orthogonalBilin Φ

variable [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]

@[simp]
theorem orthogonalBilin_topologicalClosure (W : Submodule 𝕜 E) :
    orthogonalBilin B W.topologicalClosure = orthogonalBilin B W :=
  Submodule.orthogonalBilin_topologicalClosure (IsWeak.continuous_eval B) W

end NontriviallyNormedField

section RCLike

variable [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul 𝕜 E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
  [B.IsWeak]

/-- If `E` carries the weak topology induced by `B`, then the bipolar of a submodule is its
closure. -/
theorem orthogonalBilin_flip_orthogonalBilin (W : Submodule 𝕜 E) :
    orthogonalBilin B.flip (orthogonalBilin B W) = W.topologicalClosure :=
  SetLike.coe_injective <| by
    rw [coe_orthogonalBilin_eq_polar, coe_orthogonalBilin_eq_polar,
      B.flip_polar_polar (s := W) ⟨0, W.zero_mem⟩, W.closedAbsConvexHull_eq_topologicalClosure]

theorem orthogonalBilin_flip_orthogonalBilin_of_isClosed {W : Submodule 𝕜 E}
    (hW : IsClosed (W : Set E)) : orthogonalBilin B.flip (orthogonalBilin B W) = W := by
  rw [orthogonalBilin_flip_orthogonalBilin, hW.submodule_topologicalClosure_eq]

theorem forall_mem_orthogonalBilin_apply_eq_zero_iff (W : Submodule 𝕜 E) (x : E) :
    (∀ y ∈ orthogonalBilin B W, B x y = 0) ↔ x ∈ W.topologicalClosure := by
  rw [← orthogonalBilin_flip_orthogonalBilin B, mem_orthogonalBilin]
  rfl

theorem orthogonalBilin_le_orthogonalBilin_iff {W W' : Submodule 𝕜 E} :
    orthogonalBilin B W ≤ orthogonalBilin B W' ↔ W' ≤ W.topologicalClosure := by
  rw [← le_orthogonalBilin_flip_iff_le_orthogonalBilin, orthogonalBilin_flip_orthogonalBilin]

theorem orthogonalBilin_inj {W W' : Submodule 𝕜 E} :
    orthogonalBilin B W = orthogonalBilin B W' ↔
      W.topologicalClosure = W'.topologicalClosure := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp_rw [← orthogonalBilin_flip_orthogonalBilin B, h]
  · rw [← orthogonalBilin_topologicalClosure B W, h, orthogonalBilin_topologicalClosure]

theorem orthogonalBilin_eq_bot_iff (hB : B.SeparatingRight) {W : Submodule 𝕜 E} :
    orthogonalBilin B W = ⊥ ↔ Dense (W : Set E) := by
  rw [← hB.orthogonalBilin_top, orthogonalBilin_inj, dense_iff_topologicalClosure_eq_top,
    top_unique (⊤ : Submodule 𝕜 E).le_topologicalClosure]

theorem orthogonalBilin_inf {U V : Submodule 𝕜 E} (hU : IsClosed (U : Set E))
    (hV : IsClosed (V : Set E)) :
    orthogonalBilin B (U ⊓ V) =
      orthogonalBilin B (orthogonalBilin B.flip (orthogonalBilin B U ⊔ orthogonalBilin B V)) := by
  rw [orthogonalBilin_sup, orthogonalBilin_flip_orthogonalBilin_of_isClosed B hU,
    orthogonalBilin_flip_orthogonalBilin_of_isClosed B hV]

theorem orthogonalBilin_iInf {ι : Sort*} {U : ι → Submodule 𝕜 E}
    (hU : ∀ i, IsClosed (U i : Set E)) :
    orthogonalBilin B (⨅ i, U i) =
      orthogonalBilin B (orthogonalBilin B.flip (⨆ i, orthogonalBilin B (U i))) := by
  simp_rw [orthogonalBilin_iSup, orthogonalBilin_flip_orthogonalBilin_of_isClosed B (hU _)]

end RCLike

end IsWeak

end LinearMap
