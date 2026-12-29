# 精确零失真与失真趋零

本批完整对应《信息论》第十二章练习 12.2 及其配对答案。原文和答案固定于 Git `37c3c1b29ead8fc126872ee508b73188422f7a03`。

[精确零失真与渐近码率](Comparison.lean)证明四分之一参数的 Bernoulli 积律有完全支撑。有限块零平均失真迫使每个输入字正确复原，于是编码函数必须是单射，字的有限编号达到 $2^n$ 的最小模板规模。

二元率失真的低失真公式与二元熵连续性给出所有存在码率极限的零极限失真码序列的下界。恒等测试信道、递减松弛和第四批的确定性可达定理给出实际达到的序列。复用此前的精确整数比较，验证 $h_2(1/4)$ 的四位小数舍入。

- [教材原文](../../../../../books/information-theory/12_lossy_block_coding_theorem.md)
- [配对题解](../../../../../books/information-theory/SOLUTIONS.md#第十二章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../source-anchors/book-information-theory/22-lossy-zero-and-vanishing.md)
