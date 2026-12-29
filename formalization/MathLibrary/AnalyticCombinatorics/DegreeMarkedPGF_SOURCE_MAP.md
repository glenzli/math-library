# 练习13.1：真图树多变量度数标记生成多项式

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，原题80–84、配答 SOLUTIONS.md 821–829、直接上下文7–14。稳定锚 h-c4658885c07e2b67。

| 原文和配答义务 | 真 Lean 证据 |
| --- | --- |
| 实际 N_r 及各标记独立真正多项式、真均匀 PGF | degreeMarkCount, treeDegreeMarkWeight_by_type, actualDegreeMarkedPGF |
| 真单盒级数、真实树占位总和和实际指定度纤维计数 | degreeMarkSingleBox_exp, treeOccupancyExponent_mem, treeOccupancy_fiber_card, treeDegreeMarkWeight_sum_fibers |
| 真一般 (13.1) 形式系数 | degreeMarkSingleBox_power_coeff, degreeMarkedPGF_general |
| 真五点系数三贡献及 PGF | twoDegreeBox_initial, fiveDegreeBox_cube_coeff, fiveDegreeMarkedPGF_egf |
| 实际125个字重复类型、真实标记计数、图树双射传递、独立 PGF | smallWordType, smallWord_repetition_counts, smallWord_repetition_marks, smallWordMark_sum, smallWordMarkCount_tree, treeDegreeMark_eq_smallWord, fiveDegreeMarkedPGF_direct |

直接有限字验证使用 Lean kernel decide 而非 native_decide，无额外公理；真实多变量形式系数与实际图树/字两个算法。一般(13.1)为直接上下文不重复编号计数。固定 Lean4.29.1/Mathlib5e932f97，源、配答、公理严格验收见 JSONL。
