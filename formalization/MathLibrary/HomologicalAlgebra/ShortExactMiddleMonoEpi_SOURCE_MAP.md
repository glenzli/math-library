# Short exact diagram: mono and epi middle arrows

- Exact source: [books/homological-algebra/01_abelian_categories_and_exact_sequences.md:174–178](../../../books/homological-algebra/01_abelian_categories_and_exact_sequences.md#L174-L178), SHA256 `55e6b1388efc409ac0461827e20c1a2c4c69f3dad439634a449968b445f585ec`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:13–19](../../../books/homological-algebra/SOLUTIONS.md#L13-L19), SHA256 `69d64d7a4423fdea128a63fe6e91f3ef10e781442ad56d17da1b9edfd430aad6`.
- Referenced short exact diagram statement line 90 SHA256 `d0e549f2e83136d6e8881e4f19d82fc7f1ce1f7e91d6d8af154d158158e3b165`.
- Fixed Git revision: `d0a4ec4c212c879c27ca4f6357b4b2993aae5a77`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`.

题面174–178、配对解答13–19及所引定理1.8的交换图90行与固定 HEAD、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 及当前工作树逐字一致。任意阿贝尔范畴中，两行由实际 ShortComplex S₁、S₂ 的 ShortExact 数据给出；同态 φ:S₁→S₂ 包装两交换方块，τ₁、τ₂、τ₃ 对应原文 u,v,w，f 对应 i 或 i′，g 对应 p 或 p′。Mathlib mono_τ₂_of_exact_of_mono 要求 S₁.Exact、两 f 单及两个端点分量单，得中间分量单；epi_τ₂_of_exact_of_epi 要求 S₂.Exact、两 g 满及两个端点分量满，得中间分量满，所有附加实例由两行 ShortExact 提供，无新增原文假设。已用临时匿名 example 对任意 [Abelian C]、两行 ShortExact、任意真实 φ 和端点 Mono/Epi 类型类逐一检查两定理直接应用，pinned Lean 内核通过。单态射的证明按原文零测试态射、正合提升、消去构成。满态射结论 Mathlib 采用对偶的同一真实结论，原题未规定证明方法，故两题解结论完整对应。无新 Lean 模块或重复定理。

## Exact temporary Lean verification

```lean
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
open CategoryTheory
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂)
example (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    [Mono φ.τ₁] [Mono φ.τ₃] : Mono φ.τ₂ := by
  letI := h₁.mono_f
  letI := h₂.mono_f
  exact ShortComplex.mono_τ₂_of_exact_of_mono φ h₁.exact
example (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    [Epi φ.τ₁] [Epi φ.τ₃] : Epi φ.τ₂ := by
  letI := h₁.epi_g
  letI := h₂.epi_g
  exact ShortComplex.epi_τ₂_of_exact_of_epi φ h₂.exact
```

Both exact temporary examples compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Both existing declarations used only propext, Classical.choice, Quot.sound; source-and-answer hashes verified. This record is Mathlib reuse, no new source module or duplicate proof. Only two source records are owned. No shared files, commit or push.
