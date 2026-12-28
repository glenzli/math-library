# 有限过滤扰动式的独立真实边条件核验（练习36.4）

来源：《同调代数》第36章 [练习36.4](../../../books/homological-algebra/36_finite_filtered_homological_perturbation_lemma.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，99–103行，`ch36-ex04`，区间 SHA256 `e47bfd2c8ba1101513630c75b2f4f1ae2f7a09fb7ffea425dad10b37ff45bce2`，整章 SHA256 `07721924400bdf95699fb1c54e26a702b121a17afd72a33b9267ab92560e4b30`。

配对 [练习36.4 解答](../../../books/homological-algebra/SOLUTIONS.md#第三十六章)，同固定修订，1302–1306行，`ch36-ex04-answer`，区间 SHA256 `a2d2136c633ee54367601a5501e6d7e9209955c8ec38d84825c8fb570c5a5228`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。

本题只用旧边条件公式 (36.1) 的8–11行，区间 SHA256 `2e54279aacab651758fd6108889fa00a5d526f5de69b25e22f83fc1295b1621e`，与式 (36.3) 定义的26–33行，区间 SHA256 `735f4f58a583affdbc4a7139eb7326647dcd3e42866d9b1c833542e0f39cac41`。题、答、两引用公式四个精确块在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）和当前逐字一致。练习特意要求不依赖一般扰动定理的结论；因此无需使用其尚未固定的过滤前置假设。

[Lean 源码](PerturbedSideConditions.lean) · [局部来源索引](PerturbedSideConditions_SOURCE_INDEX.jsonl)

- `adjustedH/adjustedI/adjustedP` 是实际 Mathlib 线性自同态、从小模到大模以及从大模到小模的实际不同类型线性映射。基于真实的减法和复合定义为 H=h−hAh、I=i−hAi、P=p−pAh，分别用 `*_apply` 精确核证逐向量公式。A 是任意真实线性自同态，不假设要证明的任何边条件，更不要求交换。
- `HI_four_terms` 直接将真实有类型线性复合 HI 展开成 hi−h²Ai−hAhi+hAh²Ai 四项，`HI_terms_zero` 对这四个真实复合逐项证明为零，所用假设严格只列 hi=0 和 h²=0。`HI_zero` 给出真零线性映射。没有 p 作为参数或假设。
- `H_square_four_terms` 直接在非交换自同态环中展开 H²=h²−h²Ah−hAh²+hAh²Ah；每项的相邻 h² 因子明确，`H_square_zero` 只假设 h²=0，故不需要 hi=0，更不需要 ph=0。`required_conditions` 汇总题目两项真实等式和精确旧边条件。
- 配答还提到 PH 用 ph=0 替换 hi=0；`PH_four_terms` 同样直接展开实际有类型的 PH 复合，`PH_zero` 严格只使用 ph=0 和 h²=0。并未把一般扰动引理作为任何一步的前提。

完整证明本独立练习和配答的实际线性映射代数结论，不声称构造整条新的链同伦缩减，不处理正文36.1一般定理及36.3未固定上下文或35.4等范围。无旧本地模块依赖；06:00后仅本地验证冻结，未提交推送。
