# 根树系数的实际复分析转移（定理 10.4）

固定来源：37c3c1b29ead8fc126872ee508b73188422f7a03；`books/analytic-combinatorics/10_rooted_tree_singular_expansion.md` 53–59（定理10.4），上下文 7–11、15–28、34–42。原对象为真实复 Taylor 系数，绝非单独已知 Cayley 计数的直接 Stirling 估计。局部稳定锚 `h-2b183a3156074478`。

| 源证明义务 | 局部实际证明 |
| --- | --- |
| 圆周延拓图交叠进入原内盘 | `treeChart_inner_overlap`：严格凸、实际弦点和距离估计；同圆心用真实闭包 |
| 避割线、图间真实解析恒等及单值一致 | `treeSlit_boundary`, `treeChart_exists`, `treeChart_agree`, `treeChart_critical_agree` |
| 全部圆弧紧集给统一宽度的一圈 | `treeChart_radial_projection`, `rootedTree_slit_extension`：实际开放图并集上胶合、紧集 thickening、真实径向距离 |
| 归一化 F 真正解析在全 Δ、原内盘及近1临界图确切一致 | `treeDelta_slit`, `rootedTree_delta_extension` |
| Taylor 系数可从实际归一化级数得到 | `rootedTreeNormalized_series`, `treeNormalized_coeff`, `treeHalfTaylor_coeff` |
| 实际复解析模型与真实局部余项不等式 | `treeLocalModel_analytic`, `treeLocalModel_bound` |
| 常数与一次项无高阶贡献，真正 Cauchy 余项转移 | `treeLocalModel_coeff`, `rootedTree_normalized_contour_error`，调用一般复轮廓引理 `delta_contour_transfer` |
| 原文半幂二项式精确系数、定量相对误差及常数 | `treeTransfer_half_binomial`, `treeTransfer_half_actual_binomial`, `treeTransfer_sqrt_constant`, `treeTransfer_half_error`：使用真实中心二项式相邻项递推；定量余项复用已验证的 Gamma 比率公式而不是直接根树 Stirling |
| 归一化和恢复半径的定量结果、原实际复系数 | `rootedTree_normalized_transfer`, `rootedTree_coeff_transfer`, `rootedTree_actual_coeff`, `rootedTree_actual_transfer` |

实际三重图一致性（普通/普通、普通/临界、每图/原内盘）不假定现成全域解析延拓，所有参数存在和半径严格正都在内核校验。真实一般 Cauchy 轮廓已在独立局部模块 DeltaContour 中证明。最终渐近由这一实际复转移和半幂模型的定量式推出；原文中使用 Stirling 计算局部模型误差，这里以逐步证明的 Gamma 比率同阶相对误差替代，且另有原文中心二项式精确式。固定 Lean 4.29.1 / Mathlib 5e932f97，未引入新公理或占位。
