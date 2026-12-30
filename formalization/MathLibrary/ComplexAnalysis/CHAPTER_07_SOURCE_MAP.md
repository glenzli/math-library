# 《复分析》第七章的 Lean 来源

本索引对应教材修订 `83557766cc91383beb8d514e1de88083b5494b33` 的[第七章](../../../books/complex-analysis/07_laurent_expansion_on_annuli.md)及[配对题解](../../../books/complex-analysis/SOLUTIONS.md#第七章)。固定修订的章文件 SHA-256 为 `68a0cea07c84cf7cbb24f263eea2c7228c461081eac2441911b6bec3c488c5e2`。原文与配答逐段散列见[来源索引](../../source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl)，稳定标识与配答关联见[锚文稿](../../source-anchors/book-complex-analysis/07-laurent-expansion-on-annuli.md)。

教材登记表中的题解整文件 SHA-256 是 `5c65f5d8c10c31f813a6f838e9ed26e0e385d25cd8f5512bd659cff387991009`，固定 Git 修订中实际题解整文件 SHA-256 是 `3b19e75893d7a727b123d6b7de015635799995003cffcdcdea41faef392ce130`。五份配答的登记文本与对应行区间一致，`data-mb-for` 和 `data-mb-solution` 逐项吻合。索引记录实际整文件散列及每份配答的区间散列。

| 正文条目 | 原文与证明行 | 对应数学内容 |
| --- | --- | --- |
| 定义 7.1　圆环域与积分圆周 | 9–16 | 两条严格径向不等式允许外半径为无穷。核对开性、中心排除、真实圆周参数和反向积分变号。 |
| 引理 7.2　同心圆之间的变形 | 17–31 | 用 Mathlib 的环域 Cauchy–Goursat 定理处理闭圆环的开邻域全纯条件，得外圈减内圈为零。 |
| 命题 7.3　双圆周 Cauchy 表示 | 32–43 | 对实际除差使用环域变形。核积分在外圈为 $2\pi i$，内圈为零，给出两圈差的 Cauchy 公式。 |
| 定义 7.4　Laurent 级数 | 48–55 | 整数幂的非负部分和主部分别用普通部分和收敛，两极限相加。 |
| 定理 7.5　Laurent 展开与系数公式 | 56–102 | 内外圆周的实际几何级数给出存在性。闭子环上的两个几何上界给出绝对值级数的一致收敛。逐项积分取得所有整数系数，推出唯一性。 |
| 例题 7.6　两条边界都可能发散 | 107–125 | 对原有理式核对两环展开、外环展开的精确收敛域、指定边界点的全纯性及两个 $c_{-1}$。 |
| 命题 7.7　去心圆盘上的系数判别 | 130–140 | 缩放延拓的 Taylor 级数给出低次 Laurent 项的充要条件，核对可去值、延拓的首项阶数和精确极点阶。 |
| 例题 7.8　改变分母的幂次 | 141–148 | 对实际指数余项核对一般 Laurent 项、分母次数 $1,2,4$ 的三种分类和二阶极点的两个主部项。 |

| 习题 | 题面行 | 题解行 | 对应数学内容 |
| --- | --- | --- | --- |
| `ch07-ex01` | 153–157 | 521–543 | 两个实际 Laurent 展开均证毕，$c_{-1}$ 分别为 $-1/4$ 和零，得到圆周积分 $-\pi i/2$ 和零。 |
| `ch07-ex02` | 159–167 | 545–557 | 逐半径估计 $\lvert c_{-m}\rvert\le M\rho^{m-\sigma}$，极限消去低次项，按首项得到阶数上界。实际负幂达到给定正阶上界。 |
| `ch07-ex03` | 169–173 | 559–570 | 反演交换系数，有全纯延拓时全部非零指数消失，实际 $z+1/z$ 给出非常数反例。 |
| `ch07-ex04` | 175–184 | 572–585 | 两个级数的精确收敛区间为闭环，开环内求导。正幂部分在实轴方向的导数发散，排除在 $2$ 处的延拓。 |
| `ch07-ex05` | 186–190 | 587–608 | 对实际逐项积分级数给出全域原函数。必要性由圆周上的导数积分为零得到。 |

第七章共 13 条完整记录，其中 2 条为新增定义，11 条为新增证明。环域变形使用 Mathlib 的现有定理。圆周矩和指数尾级数等既有声明作为证明依据。可在 `formalization/` 使用锁定的 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 复核。

```sh
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.Chapter7Applications
python3 verify_sources.py --index source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl
```
