# 截断多项式块的实际最小关系模周期与稳定不同构

来源：《同调代数》第 20 章 [练习 20.5](../../../books/homological-algebra/20_truncated_polynomial_module_blocks_and_positive_ext_tor.md) 与 [题解](../../../books/homological-algebra/SOLUTIONS.md#第二十章)，固定修订 f1c074be3383de12c0c54e2a95bad9c06b0b5b49。
- 题目第 86–90 行（ch20-ex05）；章 SHA256 992ebbbdbc7731bfc47aeed6a0bf9cce26e6f2dba754e6654ab03ff451a79c1a，区间 c440e047b356f19e9dbc425911c77914339e2b947ccc5cf6f5162ef6b2b83f97。
- 题解第 667–673 行（ch20-ex05-answer，for ch20-ex05）；固定题解文件 SHA256 36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9，区间 bfdf75056a2cd973bbc7eee4ece07e7066fe170f1c2244103c806b3522b6d7ce。
- 两个完整块与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（a8eb2c963e9919fe82d1f8d7f753b37198a88932）及当前对应块字节相同。

[Lean 源码](TruncatedSyzygyPeriod.lean) · [局部来源索引](TruncatedSyzygyPeriod_SOURCE_INDEX.jsonl)

## 练习 20.5 和题解完整证明

- 复用实际截断环、循环块与多项式计算，以及前一已独立核验的 [TruncatedStableHom](TruncatedStableHom.lean) 真实关系模注入和短正合列（WorkResult 树 a4fcccb6a7af1246fa0fecc9fc3d982ea4683565）。`syzygyKernelEquiv` 造实际 M_{m-a} 到真实商映射 R→M_a 的核的线性等价（不是仅计算长度）。
- `blockProjAlg` 实际两层商映射的合成，`blockProjAlg_kernel` 证明其核为真正原多项式理想 (X^a)；通过真实商代数等价及 Mathlib 标准多项式商维数定理，`block_finrank` 证明实际 k-finrank(M_a)=a，限制标量后的真正等价使 `block_length_eq_of_iso` 得相异块长不能同构。
- `iterSyzygyStep` 对任意 n 构造下一互补块到前一实际关系模核的等价。 `PositivePeriods` 以实际同构而非形式长度相等定义正周期；`one_period_iff` 给真正充要条件 2a=m。 `minimalPeriod_isLeast` 证明正周期的最小值为 1 或 2，既有实际等价证据又有最小性。
- 任意 1≤u<v<m 时，较短块到较长块的实际线性映射 f，其生成元值由真正核像公式得到属于 x^(v-u)M_v；任意 g 回到较短块后 gf(1)∈xM_u。 `actual_stable_class_eq` 将按实际源长表述的因子分解关系与前一真实 stable Hom quotient 等价；`free_factor_gen_in_range` 证明实际经任意有限自由模的映射在生成元处落入 x^(m-u)M_u，故若 gf−id 为其中映射，则 gf(1) 与 gf(1)−1 都在 xM_u，迫使 1∈xM_u，真实多项式整除/常数项检验 `gen_not_x_range` 给矛盾。
- `StableIso` 的两个实际线性代表必须使两复合差为实际有限自由因子分解（即真实商类中的逆）。 `distinct_blocks_not_stable_iso` 按较短者一侧证明相异非零非自由块绝不稳定同构，`complementary_blocks_not_stable_iso` 特化为题目所需的不同互补长度。

仅计此一项练习及独立配对题解，不重复计 20.3。26 个声明通过实际 pinned Lean、来源与标准公理 replay。未改旧模块、共享入口、教材或题解。
