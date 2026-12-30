# 高斯整数Bézout与唯一因子分解的精确Mathlib复用

对应[第二十一章定理21.3](../../../books/classical-number-theory/21_gaussian_integer_euclidean_factorization_and_prime_splitting.md)、[局部来源索引](../../source-anchors/book-classical-number-theory/gaussian-ufd.jsonl)、[稳定锚文稿](../../source-anchors/book-classical-number-theory/appendix-bf-gaussian-ufd.md)。

固定 Mathlib 已有 GaussianInt 的欧几里得环、整除良基及唯一分解实例。gcd 左右整除、公共因子整除gcd、非同时为零时gcd非零、Bézout线性组合，以及相互整除推出Associated，合在一起精确对应原定理第一个完整项目。WfDvdMonoid.not_unit_iff_exists_factors_eq 给非零非单位真实非空不可约多重集，乘积确等于原元素，并非只相伴。UniqueFactorizationMonoid.factors_unique 给两个不可约多重集逐元素相伴、计重数且忽略次序的唯一性，其irreducible_iff_prime 是原证明中的素性结论。九个标准声明加实际GaussianInt实例对应原文，不增加重复的Lean证明。

固定教材83557766cc91383beb8d514e1de88083b5494b33；Lean4.29.1/Mathlib5e932f97dd25535344f80f9dd8da3aab83df0fe6。

严格核验：临时审计实际综合得到 GaussianInt.instEuclideanDomain、PrincipalIdealRing.to_uniqueFactorizationMonoid.toIsWellFounded 和 PrincipalIdealRing.to_uniqueFactorizationMonoid；另特化验证了整个gcd存在/非零/唯一性/Bézout复合结论、不可约非空乘积分解、逐因子相伴唯一性，九个标准声明独立公理复验仅标准项。临时特化证明不进入仓库，无重复实现。
