# 原习题13.3 与13.5：真实一维高斯投影

固定原教材 37c3c1b29ead8fc126872ee508b73188422f7a03；13.3 原92–96、配答841–845，锚 h-110d760ae0699ab8；13.5 原104–108、配答859–867，锚 h-272c7846a451a9dd。两个对象均 proved；不重复定理13.1。

| 原对象 | 完整真实 Lean 证据 |
| --- | --- |
| 两标记 Q,v,Σ 每项 | boxPoisson_mass_012, leafDegreeTwo_Q_v_entries, markSigma_01_entries |
| 真连续线性投影 Gaussian 与真实全树占位分布 | markLinearMap_gaussian, markedLinearTree_gaussian_limit, markLinearMap_occupancy_exact, markedLinearTreeProbability_is_actual |
| 13.3 叶−二度中心消去、真均值余项趋0与极限 | leafDegreeTwoContrastProbability_eq, leafDegreeTwoContrast_mean_scaled_zero, leafDegreeTwoContrast_limit |
| 13.5 真实独立Poisson单盒 F 及均值/二次矩/方差，协方差相消 | leafDoubleDegreeThree_mark_is_indicators, leafDoubleDegreeThree_actual_PoissonBox, leafDoubleDegreeThree_single_box, leafDoubleDegreeThree_preserved_variance |
| 13.5 真实中心与一维Gaussian极限 | leafDoubleDegreeThreeProbability_eq, leafDoubleDegreeThree_limit |

复用原定理13.1实际多元概率弱收敛，真实连续线性映射下的高斯均值、协方差二次型及连续推前，未仅给代数计算。实际树全占位 PMF 与真实图度数同律已验证；两题真实标记组合与推前相等。固定 Lean4.29.1/Mathlib5e932f97，来源、配答与公理完整索引。
