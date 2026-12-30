# Approximation theory — Ch.71 exact sparse grid union and disjoint layer count

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source lines128–140 and142–147. Lower bound and paired exercise4 reserved for next batch.

- 128–140 theorem h-53c3ad48642fcd1b: 实际稀疏统一采样集合为嵌套梯形网格的有限并、点数 N_L；真实张量网格基数 2^|l|，准确纤维层数，未去重计数给二项几何有限和及严格上界 2^(L+1) binom(L+d−1,d−1)。 真实 Finset.biUnion，有限层纤维与上一批精确层子类型等价，逐层求和，已验 stars-and-bars 精确复用。严格上界加强原非严格，覆盖配答所需。
- 142–147 theorem h-1cffc7595a949b6a: 真正差层 H0=G0、H(l+1)=G(l+1)\G_l，基数 h0=1、h(l+1)=2^l，逐坐标存在唯一最小差层且不超过原层级；真实张量差层两两不交，统一采样集合恰为差层并，N_L 精确等于全部层级乘积基数之和。 直接对真实 dyadic Finset 证明嵌套差层覆盖/唯一性与 pairwise disjoint；抽取逐坐标差层证总和仍≤L，实际并集基数按不交并严格求和。下界、渐近及完整习题4留下一批。
