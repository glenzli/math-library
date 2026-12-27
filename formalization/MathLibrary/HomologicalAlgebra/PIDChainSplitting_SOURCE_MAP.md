# PID 自由链复形的逐次分裂、任意提升与收缩

来源：《同调代数》第 34 章 [第 34.1 节](../../../books/homological-algebra/34_pid_chain_smith_blocks_and_homotopy_classification.md)，引理 34.1（链模的分裂与独立提升）及练习 34.2（固定修订 7e4d45d1f65b872a74bcb72633b08b1decd0b132，7–11 行、62–66 行）。[题解 34.2](../../../books/homological-algebra/SOLUTIONS.md#第三十四章) 固定修订 1219–1223 行。章 SHA256 235bed8d65ba94fdb7006366b7b033a23c1c83470b6e2bffe20636bbc5f7e668；实际习题答案块（不含最后换行）SHA256 273766539500bdf26a0da22b04ad24a273276e4c8f29b8517dffb36826d9ecef。固定修订、当前章材料及对应确切题解块均与历史严格审校 laplace-audit-s4-homological-ch25-36-20261227（结果树 073b282e641563457cc9cb02eb5a400fa84bf726）相同。整个题解文件还有别处变动；只按固定修订和该题精确块建立索引，不触及其它答案。无稳定 h-* 锚，以精确原书区间及既有练习 ID 定位。

[Lean 源码](PIDChainSplitting.lean) · [局部来源索引](PIDChainSplitting_SOURCE_INDEX.jsonl)

## 引理 34.1 — proved

- 真实 Mathlib 整数次数 ChainComplex 的链模 C.X n、实际线性微分 C.d n (n−1)；Cycles n 是该微分的真核，BoundariesBelow n 是其真像（即教材 B_(n−1)）。在 PID 上，任意逐次有限自由链模的这两种子模都用标准 Mathlib 有限性、无挠性及 PID 自由定理证出有限自由；不假设循环或边界本来就是自由。
- ontoBoundaries 是实际微分的像限制，满射且核正是循环。sectionFromBasis 对任意索引、任何给定边界基 b、以及任意满足逐项原像条件的 lifts 作线性延拓，section_right_inverse 逐基验证为真右逆。lifts_isCompl 直接证明实际右逆的像与循环不交且两者生成整个链模（链减去自己的边界提升），并给出整个链模的线性直和同构 cycleLiftDirectSum。liftEquiv_symm_is_differential 核验逆向同构就是实际微分；liftedBasis_val 逐项验证补空间的基向量恰为原来任意指定的 lifts，不只是存在某个抽象补空间。exists_lifts_of_boundary_basis 证明任意指定的边界基均可选提升，exists_cycle_complement 利用自由边界基给出每次存在性。逐次工作不要求复形有界，故覆盖更弱的原题有界条件。

## 练习 34.2 — proved，题解全部结论核验

- 若真实有限自由 PID 链复形无环，intoCycles_surj 从实际各次 ExactAt 证明上一级微分满射至真循环，cycleSection 利用已证循环模自由而选择真正右逆。cycleProjection 从任意链中减去边界提升，是到真循环的投影；cycleProjection_id 核验在实际循环上为恒等。contractionMap 逐次构造 s p；contraction_identity 严格验证 d_(n+1) h_n+h_(n−1)d_n=id，acyclicContraction 给出实际 Mathlib `Homotopy (𝟙 C) 0`。此证明不依赖预设未排序 Smith 分类，而直接得出原题的可缩结论。
- 复用既有 IntegerResolutions 中真正的模二短正合列，badComplex 在次数 2,1,0 放入 Z --2→ Z --mod 2→ Z/2，高次链项为零。badComplex_d 核对每条实际微分，badComplex_acyclic 核验所有次数正合。若可缩，真实 Homotopy.comm 0 强制存在模二约化的截面；其在 1 的值应被 2 杀掉，在整数中必零，故不可能约化为 1；badComplex_not_contractible 严格否定实际 chain homotopy 的存在，而非只说明目标非投射。与原题解 34.2 两部分全部结论相同。没有声称相邻的 Smith 不变量完整分类、其它练习或题解已形式化。
