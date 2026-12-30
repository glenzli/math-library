# 对数的两个实际正积分

对应[第十八章配题18.2](../../../books/classical-number-theory/18_logarithm_linear_forms_and_common_denominator_bounds.md)、[原配答](../../../books/classical-number-theory/SOLUTIONS.md#第十八章)、[Lean模块](LogSmallIntegral.lean)、[局部来源索引](../../source-anchors/book-classical-number-theory/log-small-integral.jsonl)与[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-af-log-small-integral.md)。

使用原文定义的真实I_n，建立一般a>0、a<b时被积函数连续可积且严格正；针对a=1,b=2,n=1,2给出配答中的两个实际代数展开，直接构造实际原函数并核验导数，应用微积分基本定理得I₁=3log2−2和I₂=13log2−9。严格正性给出两个实际有理下界2/3、9/13，并核对第二个严格更强。未调用已有log2数值估值。不宣称一般线性形式已完成。

固定教材83557766cc91383beb8d514e1de88083b5494b33与原文、配答字节一致；本地主线62d4a8d。Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6单目标严格编译，八公开声明独立公理复验仅标准公理；一个完整配题，无部分项。未修改公共入口，未全量构建。

复验：

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.LogSmallIntegral
python3 verify_sources.py --index source-anchors/book-classical-number-theory/log-small-integral.jsonl
```
