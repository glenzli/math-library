# 练习14.1、14.3 真实无根树 EGF 与临界概率

固定原修订 37c3c1b29ead8fc126872ee508b73188422f7a03；14.1原70–74、配答872–879，锚 h-08c0d72870b8caae；14.3原82–86、配答893–897，锚 h-83537dc0168603c0。两个独立习题完整 proved。

| 真义务 | Lean |
| --- | --- |
| 14.1实际有根选择/无根图计数与实际系数关系 | unrootedTree_coeff_from_rooted, unrootedTree_coeff_formula, unrootedTree_first_counts, unrootedTree_first_coeffs |
| 真临界无根系数、非负与标根 | criticalUnrootedTreeWeight_formula, criticalUnrootedTreeWeight_pos, criticalUnrootedTreeWeight_pointing |
| 真临界根树级数和、实际 Cauchy 乘积与 μ | criticalRootedTreeWeight_tsum, criticalUnrootedTreeWeight_identity, criticalRootedTreeConvolution_tsum, criticalUnrootedTreeWeight_mass, criticalUnrootedTreeWeight_firstMoment |
| 真 Stirling 相对尾和二阶发散 | criticalUnrootedTreeWeight_stirling_ratio, criticalUnrootedTreeWeight_stirling, criticalUnrootedTreeWeight_second_asymptotic, criticalUnrootedTreeWeight_second_not_summable |
| 真正整数PMF与实际Lebesgue非负矩 | criticalUnrootedTreeSizePMF, criticalUnrootedTreeSizePMF_zero, criticalUnrootedTreeSizePMF_true_mean, criticalUnrootedTreeSizePMF_true_second_infinite |

实际图计数与真实 EGF 沿用此前完整结果，临界处正式证明真实非负数值 Cauchy 乘积及收敛，不把形式级数值当成已证。固定工具链、来源/配答、标准公理均验证；不额外统计未独立编号的14.1和14.2公式辅助结论。
