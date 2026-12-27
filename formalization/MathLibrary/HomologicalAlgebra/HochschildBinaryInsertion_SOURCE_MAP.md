# 悬移 Hochschild 微分：二上链符号与闭乘法

来源：《同调代数》第32章 [练习32.2](../../../books/homological-algebra/32_hochschild_insertions_and_minimal_a_infinity_coordinates.md) 和 [配对题解](../../../books/homological-algebra/SOLUTIONS.md#第三十二章)，固定修订 `c995959c00fa4a5cadecda72a317ca044631d5da`。题目65–69行，`ch32-ex02`，SHA256 `c3ed0a7385bf7ff6b17f9c449f2f305e99c6291f3676503b58e8f1e5d680bdfe`；题解1139–1147行，`ch32-ex02-answer`，SHA256 `46d2628a51203d147c2e9922ae31747364fdfc80ee70cdab6042660cdef2118b`。全文件哈希见局部索引。两块都严格匹配历史首次审校 `laplace-audit-s4-homological-ch25-36-20261227` 树 `073b282e641563457cc9cb02eb5a400fa84bf726` 与当前对应块。

[Lean 源码](HochschildBinaryInsertion.lean) · [局部来源索引](HochschildBinaryInsertion_SOURCE_INDEX.jsonl)

## 严格完成本练习及配对题解

- 真正的二、三线性上链空间 `Binary`、`Ternary` 用 Mathlib 已有柯里化线性映射；`insertLeft`、`insertRight` 定义在这些空间，逐项核对其作用为 \(q(p(a,b),c)\)、\(q(a,p(b,c))\)。
- `secondSlotSign` 从悬移后输入次数−1、二上链次数1实际计算整数幂为−1；`exchangeSign` 从两个二上链的奇次数实际计算交换子符号为−1。两者都明确通过定理核证，不预置四项差。
- `shiftedInsert` 与 `shiftedBracket` 按符号定义真实三线性上链。 `mulCochain` 直接复用 Mathlib 代数乘法的线性映射。
- `shiftedDifferential_apply` 与 `ordinaryDifferential_apply` 分别计算两种四项公式，并在 `shiftedDifferential_eq_neg_ordinary` 中证明真正上链空间等式；`multiply_is_closed_shifted` 与 `multiply_is_closed_ordinary` 用结合律验证乘法闭上链；`shifted_closed_iff_ordinary_closed` 说明闭上链集合完全相同。
- 额外核验 `ordinaryDifferentialOne` 与实际 `ordinaryDifferential_comp_one_eq_zero`，即一次到二次到三次通常微分复合为零，以及真实空间的线性微分 `ordinaryDifferentialLinear`。
- 仅计一个完整练习和配对解答；不把低元数验证冒充一般分次任意元数余导子定理、任意余代数坐标同构或同调与 Ext 的比较。对任意域（包括特征二）成立，无除以二。26个声明实际 pinned Lean 编译，标准允许公理。
