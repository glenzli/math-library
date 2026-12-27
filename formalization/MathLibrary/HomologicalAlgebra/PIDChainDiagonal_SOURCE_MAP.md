# PID 链复形的同时 Smith 对角块化与同伦分类

来源：《同调代数》第 34 章 [第 34.2 节](../../../books/homological-algebra/34_pid_chain_smith_blocks_and_homotopy_classification.md)，定理 34.2（链复形的 Smith 二项块）（固定修订 7e4d45d1f65b872a74bcb72633b08b1decd0b132，24–33 行）。章 SHA256 235bed8d65ba94fdb7006366b7b033a23c1c83470b6e2bffe20636bbc5f7e668 与历史严格审校 laplace-audit-s4-homological-ch25-36-20261227（结果树 073b282e641563457cc9cb02eb5a400fa84bf726）及当前 HEAD、工作树一致。无稳定 h-* 锚，按固定修订的精确字节区间索引。

[Lean 源码](PIDChainDiagonal.lean) · [局部来源索引](PIDChainDiagonal_SOURCE_INDEX.jsonl)

## 已证明
- 在实际 Mathlib 整数次 ChainComplex 中，boundaryInCycles 是实际微分像在实际循环核中的子模，belowToInside 给出相邻两个边界表示的线性同构。对每个实际边界子模嵌入循环模，复用 Mathlib 的 Basis.SmithNormalForm，得到真实 Smith 对角基；循环和边界基的独立提升复用已发布的 PIDChainSplitting（a5100d5f45bcba3bda315999df2313a17dbf04b6）。smithCoeff_ne_zero 逐个验证真正非零标量，不将注入的结论作为假设。bRank_eq_finrank_boundary 和 unpaired_count 精确证明配对数为边界秩、未配对数为循环秩减边界秩。
- coordinates 结合每次独立选择的循环基与前次边界提升基。diagonalInsert_paired 验证每一条配对标量，diagonalInsert_unpaired 验证未配对项无入射。diff_coordinates_diagonal 证明实际微分杀掉当前循环坐标，且仅把提升坐标经之前选定的 Smith 对角系数送入对应下层循环坐标，其余为零。**另行构造实际 blockComplex，而非把原微分共轭后直接命名为标准形**：每次有限坐标乘积由循环坐标和前一级边界坐标组成，blockStep 是第二坐标到第一坐标的明确对角插入，其他全零；以该结构独立证明相邻差分复合为零。simultaneousBlockIso 给 C 与这个真实块复形的全局链同构（ULift 仅用于宇宙大小统一），并以 blockComplex_d_paired/unpaired 验证实际目标复形的每个坐标。
- cycleResidues 是真实循环到未配对 R 坐标和每个配对坐标的 R/(a_j) 的线性映射；cycleResidues_kernel 确定其核恰等于原始的真实边界子模，cycleResidues_surjective 逐项选择商代表证明满射。homologyCycleQuotient 与实际范畴同调对齐，homologyCoordinatesEquiv 由真正核、满射及商模构造同构到上述自由坐标和循环商模；coeffQuotient_subsingleton_iff_unit 精确证实单位块的该商因子为零且只有单位时为零。
- 原文同伦分类的双向陈述已完整证明为 homotopy_equiv_iff_homology。证明不依赖尚未形式化的有序不变量：先用 splitCoordinates 给出实际循环与前一层边界的分裂坐标；liftCycles_quotient 利用循环模自由性对任意给定的真正同调商映射取提升，liftBoundary 证明它真实限制在边界内，liftChainMap 给实际链映射。对逐次同调的互逆同构，compositeError 精确证明两次提升的差值在真实边界内，compositeHomotopy_correct 逐次核验实际链同伦恒等式，compositeLiftsHomotopy 给 Mathlib 真正 Homotopy，homotopyEquiv_of_homologyIso 构造真正 HomotopyEquiv。必要性复用 Mathlib HomotopyEquiv.toHomologyIso。对任意逐次有限自由链均有效，含原文有界情形；不以同调等价直接作为链同伦等价的假设。

## 覆盖边界
本模块完整验证了同时标量块化（作为明确逐次有限坐标的实际链同构）、相同坐标下精确同调商及双向实际链同伦分类。**Mathlib 所复用 Smith 基结构不含 a_i | a_{i+1} 的不变量因子排序约束；该排序存在性、以有序不变量表达的分解、以及在具体块直和上单独定义并移除单位二项子块的收缩投影尚未在此模块独立核验**。所以原定理保守标为 partial，不以完整链同伦分类倒推未证排序，也不声称后续推论34.3的最小秩成立已经形式化。未改共享入口、已发布旧模块、教材正文或题解。只用 Mathlib 标准公理。
