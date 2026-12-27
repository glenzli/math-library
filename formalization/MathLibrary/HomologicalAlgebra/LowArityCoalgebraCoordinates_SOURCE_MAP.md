# 低元数余代数坐标反演

来源：《同调代数》第32章 [练习32.1](../../../books/homological-algebra/32_hochschild_insertions_and_minimal_a_infinity_coordinates.md) 与 [配对题解](../../../books/homological-algebra/SOLUTIONS.md#第三十二章)，固定修订 `c995959c00fa4a5cadecda72a317ca044631d5da`。题干59–63行，`ch32-ex01`，SHA256 `80bb1041d5685952778e0677509d962af1f8b4abdde58ea4a20de55c8c7ebb41`；题解1129–1137行，`ch32-ex01-answer`，SHA256 `2b0e057783464b6015f414881dae54295054db0bad7567035548da89ed5d78a9`。文件哈希见局部索引。两完整块逐字匹配历史严格审校 `laplace-audit-s4-homological-ch25-36-20261227` 树 `073b282e641563457cc9cb02eb5a400fa84bf726` 和当前相应块。

[Lean 源码](LowArityCoalgebraCoordinates.lean) · [局部来源索引](LowArityCoalgebraCoordinates_SOURCE_INDEX.jsonl)

## 完整练习与配对题解

- `Binary`、`Ternary` 是任意域上向量空间的实际柯里化二、三线性映射。 `composeLeft`、`composeRight` 是真实三线性映射，分别核证其求值为 $F_2(G_2(a,b),c)$ 与 $F_2(a,G_2(b,c))$。
- 固定 $F_1=G_1=1$；`compTwo` 是元数二全部两种连续有序分块的投影，`compThree` 枚举元数三的四分块；`compTwo_apply`、`compThree_apply` 逐值验证实际复合投影公式。
- `inverseTwo/Three` 定义真实逆投影，求值式核对 $G_2=-F_2$、$G_3=-F_3+F_2(F_2,1)+F_2(1,F_2)$；`comp_two_right/left`、`comp_three_right/left` 严格证明两侧二、三元投影均为零，正是恒等坐标的相应投影。
- `inverse_components_unique` 从一侧两个复合投影为零推出逆投影公式唯一；`BinaryDegreeZero`、`TernaryDegreeZero` 在任意整数分次齐次子空间上定义实际次数零；`inverseTwo_degreeZero`、`inverseThree_degreeZero` 证明逆分量保持次数零。这是源文不额外加入换位符号的前提。
- 仅完整计此练习与配对题解。并非任意长度非空张量余代数的整体逆命题32.1或最小结构等价定理；无特征限制。23个声明通过实际 pinned Lean 和精确公理核验。
