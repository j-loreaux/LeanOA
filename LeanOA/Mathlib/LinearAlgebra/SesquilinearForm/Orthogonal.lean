module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-! # Additional API for `Submodule.orthogonalBilin` -/

@[expose] public section

open Module LinearMap

variable {R R₁ R₂ M M₁ M₂ : Type*}

namespace Submodule

section Semilinear

variable [CommSemiring R] [CommSemiring R₁] [CommSemiring R₂]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid M₁] [Module R₁ M₁]
variable [AddCommMonoid M₂] [Module R₂ M₂]
variable {I₁ : R₁ →+* R} {I₂ : R₂ →+* R}
variable {B : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M}

theorem orthogonalBilin_eq_biInf (S : Submodule R₁ M₁) :
    orthogonalBilin B S = ⨅ x ∈ S, ker (B x) := by
  ext; simp

theorem orthogonalBilin_span (s : Set M₁) :
    orthogonalBilin B (span R₁ s) = ⨅ x ∈ s, ker (B x) := by
  ext; simp

theorem iSup_orthogonalBilin_le_orthogonalBilin_iInf {ι : Sort*} (f : ι → Submodule R₁ M₁) :
    ⨆ i, orthogonalBilin B (f i) ≤ orthogonalBilin B (⨅ i, f i) :=
  iSup_le fun i ↦ orthogonalBilin_le (iInf_le f i)

@[simp]
theorem orthogonalBilin_top_eq_bot_iff : orthogonalBilin B ⊤ = ⊥ ↔ B.SeparatingRight := by
  rw [orthogonalBilin_top_eq_ker, separatingRight_iff_flip_ker_eq_bot]

alias ⟨_, _root_.LinearMap.SeparatingRight.orthogonalBilin_top⟩ := orthogonalBilin_top_eq_bot_iff

theorem orthogonalBilin_eq_top_iff (hB : B.SeparatingLeft) {S : Submodule R₁ M₁} :
    orthogonalBilin B S = ⊤ ↔ S = ⊥ := by
  refine ⟨fun h ↦ ?_, by simp +contextual⟩
  rw [eq_bot_iff, ← (flip_separatingRight.mpr hB).orthogonalBilin_top,
    le_orthogonalBilin_flip_iff_le_orthogonalBilin, h]

end Semilinear

section Linear

variable [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

section Maps

variable {M₁' M₂' : Type*} [AddCommMonoid M₁'] [Module R M₁'] [AddCommMonoid M₂'] [Module R M₂']

variable (B : M₁ →ₗ[R] M₂ →ₗ[R] M) in
/-- The orthogonal complement of the range of `f` is the kernel of `(B ∘ₗ f).flip`. -/
theorem orthogonalBilin_range (f : M₁' →ₗ[R] M₁) :
    orthogonalBilin B (range f) = ker (B ∘ₗ f).flip := by
  rw [← map_top, orthogonalBilin_map, orthogonalBilin_top_eq_ker]

/-- If `g` is adjoint to `f` relative to the bilinear maps `B` and `B'` (i.e.,
`B' (f x) y = B x (g y)`), then the range of `g` is contained in the orthogonal complement of the
kernel of `f`.

The hypothesis is stated in the form of the right-hand side of
`LinearMap.isAdjointPair_iff_comp_eq_compl₂`, since `LinearMap.IsAdjointPair` currently requires
both bilinear maps to take their two arguments from the same module. -/
theorem range_le_orthogonalBilin_ker {B : M₁ →ₗ[R] M₂ →ₗ[R] M} {B' : M₁' →ₗ[R] M₂' →ₗ[R] M}
    {f : M₁ →ₗ[R] M₁'} {g : M₂' →ₗ[R] M₂} (hfg : B' ∘ₗ f = B.compl₂ g) :
    range g ≤ orthogonalBilin B (ker f) := by
  rintro _ ⟨y, rfl⟩
  simp +contextual [← compl₂_apply, ← hfg]

end Maps

section Dual

variable {B : M₁ →ₗ[R] M₂ →ₗ[R] R}

theorem map_flip_orthogonalBilin_le_dualAnnihilator (S : Submodule R M₁) :
    map B.flip (orthogonalBilin B S) ≤ S.dualAnnihilator := by
  rw [← comap_dualAnnihilator_eq_orthogonalBilin]
  exact map_comap_le _ _

theorem dualCoannihilator_le_orthogonalBilin_flip_comap (Φ : Submodule R (Dual R M₁)) :
    Φ.dualCoannihilator ≤ orthogonalBilin B.flip (comap B.flip Φ) := by
  rw [← dualCoannihilator_map_eq_orthogonalBilin]
  exact dualCoannihilator_anti (map_comap_le _ _)

end Dual

end Linear

end Submodule
