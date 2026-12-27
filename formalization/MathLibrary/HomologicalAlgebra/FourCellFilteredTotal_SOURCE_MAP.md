# 四格双复形：真实楼梯微分与总上同调

来源：《同调代数》第30章 [练习30.4](../../../books/homological-algebra/30_cartan_eilenberg_resolutions_and_composite_derived_functors.md) 和 [配对题解](../../../books/homological-algebra/SOLUTIONS.md#第三十章)，固定修订 `c995959c00fa4a5cadecda72a317ca044631d5da`。题目65–69行，`ch30-ex04`，SHA256 `7d78a8165a32f1d1c472197ec030fd80528b795ae0cefc2cf85b278b719ce44f`；题解1065–1073行，`ch30-ex04-answer`，SHA256 `e742a2e4c7578621c74ba64531d30af554efb65c540a0a760ea0506860b2027f`。整文件哈希见局部索引。两完整块与历史严格审校 `laplace-audit-s4-homological-ch25-36-20261227` 树 `073b282e641563457cc9cb02eb5a400fa84bf726` 及当前对应块逐字一致。

[Lean 源码](FourCellFilteredTotal.lean) · [局部来源索引](FourCellFilteredTotal_SOURCE_INDEX.jsonl)

## 完成整个练习与配对题解

- 两个实际整模 $\mathbb Z^2$ 的源基 $(a,c)$、靶基 $(b,z)$；`differential` 定义矩阵 (-1,1;0,m)，`differential_a/c` 逐基验证符号。真实列滤过 `filtration` 下降且由总微分保持，`Tail` 是第一/第二列尾子模。
- `headQuotientEquiv` 与 `tailEquiv` 是真实商与子模坐标。 `horizontalP1` 是列1在关联分次上的真实微分，`horizontalP1_coordinate`、`horizontalP1_bijective` 证明该列的微分同恒等并消去。于是只剩列0的度1与列2的度2，第一阶微分无目标。
- `Z2` 是真实总 D 在列尾上的原像；`mem_Z2` 证明其元素必须满足两个坐标相等；`second_page_ambiguity_zero` 证明列1提升/入射歧义为零（度0无项，列3无项），因此第二页源的真实代表为 $(a,a)$。 `sourceEquiv`、`source_lift_preserves_head`、`secondDifferential_any_lift` 证明实际合法提升保持领先类且结果与提升无关。
- `secondDifferential` 是总 D 在楼梯子模上的实际限制并落到真实列2子模，`secondDifferential_coordinate` 核证二阶微分 $d_2(a)=ma$。 `secondDifferential_injective` 对 $m\ge2$ 真单射；`stablePageEquiv` 核对真实余核为 $\mathbb Z/m$ 且代表保留；`no_later_differential` 从0到2的列支撑排除阶数≥3的可能非零微分。
- `totalComplex` 是实际 Mathlib 上链复形，`total_d_squared` 核证平方零；`totalH1_zero`、`totalH2Equiv`、`total_other_cohomology_zero` 直接给真实总上同调（非维数代理）。对总矩阵独立行消去：`differential_injective`、`range_differential_eq_ker_residual`、`totalCokernelEquiv_mk` 证明真核零、真正余核为 z 坐标取模的 $\mathbb Z/m$。 `stableToTotal` 是真实列2包含所诱导的商映射，`stableToTotal_bijective` 核证存活类到总余核同构。
- 仅计此四格具体楼梯/滤过计算和配对练习。没有声称一般 Grothendieck 谱序列、任意双复形收敛、或与一般 Mathlib SpectralSequence 类型的比较。60个声明实际 pinned Lean 编译与逐项公理验证。
