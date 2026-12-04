module

public import LeanOA.Mathlib.Analysis.LocallyConvex.OrthogonalBilin
public import LeanOA.Mathlib.Analysis.Normed.Operator.Quotient
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Algebra.Module.Complement

@[expose] public section

/-! # Weak⋆ closed subspaces of a dual space are dual spaces

If `N` is a weak⋆ closed subspace of the dual of a normed space `X`, then `N` is isometrically
isomorphic to the dual of `X ⧸ orthogonalBilin (topDualPairing 𝕜 X) N`, where
`orthogonalBilin (topDualPairing 𝕜 X) N` is the subspace of `X` on which every element of `N`
vanishes.

## Main declarations

+ `Submodule.dualQuotientOrthogonalBilin`: the isometric embedding of the dual of
  `X ⧸ orthogonalBilin (topDualPairing 𝕜 X) N` into the dual of `X`, given by precomposition with
  the quotient map.
+ `Submodule.equivDualQuotientOrthogonalBilin`: if `N` is weak⋆ closed, the isometric isomorphism
  between `N` and the dual of `X ⧸ orthogonalBilin (topDualPairing 𝕜 X) N`.
-/

open scoped NNReal ComplexOrder

open Submodule

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

namespace Submodule

variable (N : Submodule 𝕜 (StrongDual 𝕜 X))

/-- If `N` is weak⋆ closed, then a functional vanishing on `orthogonalBilin (topDualPairing 𝕜 X) N`
lies in `N`. -/
lemma forall_mem_orthogonalBilin_topDualPairing_apply_eq_zero_iff
    (hN : IsClosed (WeakDual.toStrongDual ⁻¹' (N : Set (StrongDual 𝕜 X)) : Set (WeakDual 𝕜 X)))
    (φ : StrongDual 𝕜 X) :
    (∀ x ∈ orthogonalBilin (topDualPairing 𝕜 X) N, φ x = 0) ↔ φ ∈ N := by
  let N' := comap (WeakDual.toStrongDual (𝕜 := 𝕜) (E := X)).toLinearMap N
  have hN' : IsClosed (N' : Set (WeakDual 𝕜 X)) := hN
  convert! LinearMap.IsWeak.forall_mem_orthogonalBilin_apply_eq_zero_iff (weakDualPairing 𝕜 X) N'
    (StrongDual.toWeakDual φ) using 1
  rw [hN'.submodule_topologicalClosure_eq]
  rfl

/-- The isometric embedding of the dual of `X ⧸ orthogonalBilin (topDualPairing 𝕜 X) N` into the
dual of `X` given by precomposition with the quotient map. -/
noncomputable def dualQuotientOrthogonalBilin :
    StrongDual 𝕜 (X ⧸ orthogonalBilin (topDualPairing 𝕜 X) N) →ₗᵢ[𝕜] StrongDual 𝕜 X where
  toFun g := g.comp (orthogonalBilin (topDualPairing 𝕜 X) N).mkQL
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := ContinuousLinearMap.opNorm_comp_mkQL

@[simp]
lemma dualQuotientOrthogonalBilin_apply
    (g : StrongDual 𝕜 (X ⧸ orthogonalBilin (topDualPairing 𝕜 X) N)) (x : X) :
    N.dualQuotientOrthogonalBilin g x = g (Submodule.Quotient.mk x) :=
  rfl

/-- A functional on `X` vanishing on `orthogonalBilin (topDualPairing 𝕜 X) N` factors through the
quotient. -/
lemma exists_dualQuotientOrthogonalBilin_eq {f : StrongDual 𝕜 X}
    (hf : ∀ x ∈ orthogonalBilin (topDualPairing 𝕜 X) N, f x = 0) :
    ∃ g, N.dualQuotientOrthogonalBilin g = f :=
  ⟨(orthogonalBilin (topDualPairing 𝕜 X) N).liftQL f hf, rfl⟩

/-- If `N` is a weak⋆ closed subspace of the dual of `X`, then `N` is isometrically isomorphic to
the dual of `X ⧸ orthogonalBilin (topDualPairing 𝕜 X) N`. -/
noncomputable def equivDualQuotientOrthogonalBilin
    (hN : IsClosed (WeakDual.toStrongDual ⁻¹' (N : Set (StrongDual 𝕜 X)) : Set (WeakDual 𝕜 X))) :
    N ≃ₗᵢ[𝕜] StrongDual 𝕜 (X ⧸ orthogonalBilin (topDualPairing 𝕜 X) N) :=
  let Ψ : StrongDual 𝕜 (X ⧸ orthogonalBilin (topDualPairing 𝕜 X) N) →ₗᵢ[𝕜] N :=
    { toFun g := ⟨N.dualQuotientOrthogonalBilin g,
        (N.forall_mem_orthogonalBilin_topDualPairing_apply_eq_zero_iff hN _).mp fun x hx ↦ by
          simp [(Submodule.Quotient.mk_eq_zero _).mpr hx]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      norm_map' g := N.dualQuotientOrthogonalBilin.norm_map g }
  (LinearIsometryEquiv.ofSurjective Ψ fun f ↦
    have ⟨g, hg⟩ := N.exists_dualQuotientOrthogonalBilin_eq (f := f.val)
      fun x hx ↦ by simpa using mem_orthogonalBilin.mp hx f.val f.property
    ⟨g, Subtype.ext hg⟩).symm

lemma dualQuotientOrthogonalBilin_equivDualQuotientOrthogonalBilin_apply
    (hN : IsClosed (WeakDual.toStrongDual ⁻¹' (N : Set (StrongDual 𝕜 X)) : Set (WeakDual 𝕜 X)))
    (f : N) :
    N.dualQuotientOrthogonalBilin (N.equivDualQuotientOrthogonalBilin hN f) = f :=
  congr(Subtype.val $((N.equivDualQuotientOrthogonalBilin hN).symm_apply_apply f))

/-- The defining property of `equivDualQuotientOrthogonalBilin`. -/
@[simp]
lemma equivDualQuotientOrthogonalBilin_apply_mk
    (hN : IsClosed (WeakDual.toStrongDual ⁻¹' (N : Set (StrongDual 𝕜 X)) : Set (WeakDual 𝕜 X)))
    (f : N) (x : X) :
    N.equivDualQuotientOrthogonalBilin hN f (Submodule.Quotient.mk x) = (f : StrongDual 𝕜 X) x :=
  congr($(N.dualQuotientOrthogonalBilin_equivDualQuotientOrthogonalBilin_apply hN f) x)

end Submodule
