# Exact right-adjoint preservation of injectives: direct Mathlib reuse

- Exact source: [books/homological-algebra/30_cartan_eilenberg_resolutions_and_composite_derived_functors.md:59–63](../../../books/homological-algebra/30_cartan_eilenberg_resolutions_and_composite_derived_functors.md#L59-L63), SHA256 `4f05ae54ed84f9917fef0ac888f85ea857312ab495027ce18ed19be9e9dca38b`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:1059–1063](../../../books/homological-algebra/SOLUTIONS.md#L1059-L1063), SHA256 `6d5c236a8fbbd26137f44e1e06f1ef946aba620fad8ab1cf7aeb771d25001d78`.
- Fixed Git revision: `cad63f8c3f9c3e9bd1947d844526c484b0fadfd9`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: 25–37: `1ed82b83976cd1f9bc97240d79b625b10b70748f1cba00c9cd19085c442e41c5`.

## Mathematical scope

原题59–63、解答1059–1063及原定理30.1的无高阶导出条件语境25–37在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。原题的可加正合左伴随 L:B→A 用 Mathlib 的 Additive 及任意 ShortComplex 正合性保持表达，没有额外数学假设（原教材也假定所有函子可加）。直接复用 CategoryTheory.Functor.preservesMonomorphisms_of_map_exact：正合左伴随保持单态。直接复用 CategoryTheory.Injective.injective_of_adjoint：其现成证明把 B′→F(I) 在伴随同构下变成 L(B′)→I，利用注入对象的 factorThru 延拓，最后用真实伴随同构搬回，与原题答案逐步一致。直接复用 CategoryTheory.Functor.isZero_rightDerived_obj_injective_succ：现成证明正是使用 InjectiveResolution.self X 的唯一零次非零项分解，实际 Mathlib rightDerived 的正次同调是零。另将三个原声明组合成任意三个阿贝尔范畴、有足够注入对象、可加 L 和 G、原正合性与伴随假设下的精确 example，实际内核通过：Injective (F.obj I) 且每个任意自然数 n>0 有 IsZero ((G.rightDerived n).obj (F.obj I))。这正是定理30.1的无高阶导出条件；不需要预先假设 F(I) 注入或其导出为零。完整原题及题解，无新包装模块，不重复任何 Mathlib 证明，也未声称定理30.1整体 Grothendieck 谱序列已证。

## Verification

Pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6; all three named standard declarations replayed, with only standard allowed axioms. The following exact composition was independently typechecked and can be rerun as a transient check. No duplicate project module was added.

```lean
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
open CategoryTheory CategoryTheory.Limits
universe u₁ u₂ u₃ v₁ v₂ v₃
variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [EnoughInjectives A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [EnoughInjectives B]
variable {C : Type u₃} [Category.{v₃} C] [Abelian C]
variable (L : B ⥤ A) (F : A ⥤ B) (G : B ⥤ C) [G.Additive]
variable [L.Additive]
variable (hL : ∀ (S : ShortComplex B), S.Exact → (S.map L).Exact)
example (adj : L ⊣ F) (I : A) [Injective I] :
    Injective (F.obj I) ∧ ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj (F.obj I)) := by
  haveI : L.PreservesMonomorphisms := Functor.preservesMonomorphisms_of_map_exact L hL
  letI : Injective (F.obj I) := Injective.injective_of_adjoint adj I
  refine ⟨inferInstance,?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact Functor.isZero_rightDerived_obj_injective_succ G n (F.obj I)
#check CategoryTheory.Functor.preservesMonomorphisms_of_map_exact
#check CategoryTheory.Injective.injective_of_adjoint
#check CategoryTheory.Functor.isZero_rightDerived_obj_injective_succ
#print axioms CategoryTheory.Functor.preservesMonomorphisms_of_map_exact
#print axioms CategoryTheory.Injective.injective_of_adjoint
#print axioms CategoryTheory.Functor.isZero_rightDerived_obj_injective_succ

```
