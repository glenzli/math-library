# 《数值分析》第 3 章练习 3.3 与 3.4

[局部逐对象索引](SOURCE_INDEX.jsonl)固定教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`，记录两个题面和各自题解的原文哈希及 Lean 声明。[稳定锚文稿](../../../../source-anchors/book-numerical-analysis/03-lagrange-linear-applications.md)保留配对关系。

- 练习 3.3 以节点 $0,1$ 的实际 Lagrange 构造得到 $1-t/2$。`reciprocal_extrapolation_error` 使用真实二阶导数与余项，在 $(0,3/2)$ 内得到见证点并证明误差为正、绝对误差不超过 $3/4$，随后直接计算出 $3/20$。
- 练习 3.4 使用已证明的插值误差界和 $x(1-x)\le1/4$ 得到 $M/8$。`endpoint_linear_error_sharp` 对每个 $M>0$ 构造教材的二次函数，核实二阶导数的绝对值、零插值多项式和实际中点等号。
