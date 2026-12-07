module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import StacksCore.RingTheory.Morita.End
import StacksCore.Tactic.StacksAttribute

/-!
# Rieffel's bicommutant lemma

Let `A` be a ring with no nontrivial two-sided ideals and let `M` be a nonzero right ideal of
`A`, viewed as a right `A`-module. Write `A' = End_A(M)` and `A'' = End_{A'}(M)` for the
bicommutant of `M`. Stacks Lemma 11.3.1 (tag 0745) says that `A` coincides with `A''`.

In Lean a right ideal of `A` is a `Submodule Aᵐᵒᵖ A`, a right `A`-module is an `Aᵐᵒᵖ`-module,
and endomorphisms act on the left, so the natural map is the ring homomorphism
`Module.toModuleEnd (Module.End Aᵐᵒᵖ M) : Aᵐᵒᵖ →+* Module.End (Module.End Aᵐᵒᵖ M) M`. This
matches the footnote in the Stacks project: the multiplication of `A''` is opposite to
composition of endomorphisms acting on the right.

## Main results

* `IsSimpleRing.bijective_toModuleEnd_rightIdeal`: the natural map from `Aᵐᵒᵖ` to the
  bicommutant of a nonzero right ideal of a simple ring is bijective.
* `IsSimpleRing.rightIdealBicommutantEquiv`: the resulting ring isomorphism.
* `IsSimpleRing.isBalanced_rightIdeal`: equivalently, a nonzero right ideal of a simple ring is
  balanced in the sense of `IsBalanced` (as an `Aᵐᵒᵖ`-module).
-/

@[expose] public section

open MulOpposite

namespace IsSimpleRing

variable {A : Type*} [Ring A]

/-- Left multiplication by an element `n` of a right ideal `M`, as an endomorphism of the right
`A`-module `M`. -/
def mulLeftRightIdeal (M : Submodule Aᵐᵒᵖ A) (n : M) : Module.End Aᵐᵒᵖ M where
  toFun x := ⟨n * x, by simpa using M.smul_mem (op (x : A)) n.property⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' r x := Subtype.ext (by simp [mul_assoc])

/-- **Stacks Tag 0745** (Rieffel). Let `A` be a ring without nontrivial two-sided ideals and let
`M` be a nonzero right ideal of `A`, viewed as a right `A`-module. Then the natural map from
`A` (acting on the right, i.e. from `Aᵐᵒᵖ`) to the bicommutant `End_{End_A(M)}(M)` is bijective:
`A` coincides with the bicommutant of `M`. -/
@[stacks 0745]
theorem bijective_toModuleEnd_rightIdeal [IsSimpleRing A] (M : Submodule Aᵐᵒᵖ A)
    (hM : M ≠ ⊥) :
    Function.Bijective (Module.toModuleEnd (Module.End Aᵐᵒᵖ M) (S := Aᵐᵒᵖ) M) := by
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.2 hM
  refine ⟨RingHom.injective _, fun f => ?_⟩
  -- The left ideal `A M` is two-sided since `M` is a right ideal, hence it contains `1`.
  let L : Ideal A := Submodule.span A (M : Set A)
  have : L.IsTwoSided := ⟨fun b ha => by
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using M.smul_mem (op b) hx)
    | zero => simp
    | add x y _ _ hx hy => simpa [add_mul] using L.add_mem hx hy
    | smul a x _ hx => simpa [mul_assoc] using L.mul_mem_left a hx⟩
  have h1 : (1 : A) ∈ L := by
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact Ideal.mem_toTwoSided.1 (one_mem_of_ne_zero_mem L.toTwoSided (x := (m : A))
      (by simpa using hm) (Ideal.mem_toTwoSided.2 (Submodule.subset_span m.property)))
  -- Every `y ∈ A M` admits `c` with `f (x y) = x c` for all `x ∈ M`, since `f` commutes with
  -- left multiplication by elements of `M`.
  have key : ∀ y ∈ L, ∃ c : A, ∀ x : M, (f (op y • x) : A) = x * c := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem m hm =>
      refine ⟨f ⟨m, hm⟩, fun x => ?_⟩
      have h : op m • x = mulLeftRightIdeal M x ⟨m, hm⟩ :=
        Subtype.ext (by simp [mulLeftRightIdeal])
      rw [h]
      exact congrArg Subtype.val (f.map_smul (mulLeftRightIdeal M x) ⟨m, hm⟩)
    | zero => exact ⟨0, fun x => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨c, hc⟩ := hy
      obtain ⟨d, hd⟩ := hz
      exact ⟨c + d, fun x => by simp [add_smul, hc, hd, mul_add]⟩
    | smul a y _ hy =>
      obtain ⟨c, hc⟩ := hy
      refine ⟨a * c, fun x => ?_⟩
      have h : op (a • y) • x = op y • op a • x := Subtype.ext (by simp [mul_assoc])
      rw [h, hc]
      simp [mul_assoc]
  obtain ⟨c, hc⟩ := key 1 h1
  exact ⟨op c, LinearMap.ext fun x => Subtype.ext (by simpa using (hc x).symm)⟩

/-- **Stacks Tag 0745** (Rieffel), as a ring isomorphism between `Aᵐᵒᵖ` and the bicommutant
`End_{End_A(M)}(M)` of a nonzero right ideal `M` of a simple ring `A`. -/
@[stacks 0745 "as a ring isomorphism"]
noncomputable def rightIdealBicommutantEquiv [IsSimpleRing A] (M : Submodule Aᵐᵒᵖ A)
    (hM : M ≠ ⊥) : Aᵐᵒᵖ ≃+* Module.End (Module.End Aᵐᵒᵖ M) M :=
  RingEquiv.ofBijective (Module.toModuleEnd (Module.End Aᵐᵒᵖ M) (S := Aᵐᵒᵖ) M)
    (bijective_toModuleEnd_rightIdeal M hM)

@[simp]
lemma rightIdealBicommutantEquiv_apply [IsSimpleRing A] (M : Submodule Aᵐᵒᵖ A) (hM : M ≠ ⊥)
    (a : Aᵐᵒᵖ) (x : M) : rightIdealBicommutantEquiv M hM a x = a • x := rfl

/-- **Stacks Tag 0745** (Rieffel), in terms of `IsBalanced`: a nonzero right ideal of a simple
ring is a balanced right module. -/
@[stacks 0745 "phrased with `IsBalanced`"]
theorem isBalanced_rightIdeal [IsSimpleRing A] (M : Submodule Aᵐᵒᵖ A) (hM : M ≠ ⊥) :
    IsBalanced Aᵐᵒᵖ M :=
  ⟨fun f => (bijective_toModuleEnd_rightIdeal M hM).2 f⟩

end IsSimpleRing

end
