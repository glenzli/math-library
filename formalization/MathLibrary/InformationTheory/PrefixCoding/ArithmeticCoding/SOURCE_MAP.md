# 半开区间中的二进制格

核对《信息论》第十章命题 10.1，教材固定为修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`。编译固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

`exists_bounded_cell` 令 $W=U-L$、$m=\lceil-\log_2W\rceil+1$，把 $L2^m$ 向上取整为格号。取整和 $W2^m\ge2$ 给出整个左闭右开格落在 $[L,U)$ 内。`cellFits_iff` 明确核对两端的不等号和格号范围。`exists_binary_word` 给每个合法格号构造指定位长的二进制词，保留前导零。

`shortest_word_bounds` 从所有可用级数中选择最小者，并构造对应的位词。其长度至多为 $\lceil-\log_2W\rceil+1$，并满足 $-\log_2W\le\ell<-\log_2W+2$。当 $W=Q(w)$ 时即为教材块概率的结论。

- [教材原文](../../../../../books/information-theory/10_arithmetic_intervals_and_model_mismatch.md)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [Lean 模块](DyadicCell.lean)
- [稳定锚页](../../../../source-anchors/book-information-theory/08-dyadic-cell-length.md)
