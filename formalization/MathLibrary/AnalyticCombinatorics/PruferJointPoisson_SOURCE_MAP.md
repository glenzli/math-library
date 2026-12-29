# 真实多标签联合 Poisson 与单点度事件

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，`11_random_labelled_tree_degree_statistics.md`：
- 9–18 命题11.1，稳定锚 h-b6e4bc397757e921；
- 20 例题11.2，稳定锚 h-0965c9c4fdfd8248；
- 80–84 练习11.1，配对 `SOLUTIONS.md` 752–761，稳定锚 h-41ef4697a48133ba。

| 源义务 | 实际 Lean 证据 |
| --- | --- |
| 真实指定标签/剩余类别、剩余数量严格保留 | jointBucket_some_card, jointBucket_none_card, jointWordProfile_total, jointWanted_matches |
| 精确真实字事件计数，实际下降阶乘公式 | jointWord_weight, jointBucket_weight, jointWord_count_coef, jointWord_count_exact |
| 真树—字双射与原均匀树概率，不条件化 | jointTreeVector, jointTree_count, jointTreeMass_formula, jointTreeMass_finite_average, jointTreeEventMass_actual |
| 固定 s 下降阶乘比和剩余幂极限 | jointFalling_limit, jointResidualPower_limit |
| 真实独立 Poisson(1) PMF，无限 count space，任意坐标事件因子化 | jointPoissonWeight_sum, jointPoissonPMF, jointPoissonMass_formula, jointPoissonMass_hasSum, jointPoisson_independent_sets |
| 真实有限联合 PMF、逐点及全部联合事件统一收敛 | jointTreeMass_pointwise, jointTreeMass_hasSum, jointTreePMF, jointTree_min_limit, jointTree_abs_limit, jointTree_event_error, jointTree_event_limit |
| r=n 不可偷换成独立全标签 | jointTree_full_sum, jointTree_full_not_independentPoisson |
| 任意预指定顶点真实重标号度事件、1+Poisson 极限 | singleDegree_relabel_event, singleDegree_event_actual, singleCoordinateEquiv, singleDegree_poisson_event, singleDegree_event_limit |
| 度一、二分别 e^-1；真实总度及极端大度可发生 | singleDegree_one_limit, singleDegree_two_limit, singleDegree_total, singleDegree_maximal_probability |
| 练习的真实度事件、四个精确有理概率、真实均值 | actualDegree_probability, actualDegree_five_probabilities, actualDegree_five_mean |

三原编号对象均完整。命题11.1 的精确有限计数不假设独立占位盒（只有真实位置字的均匀计数）；独立是极限实际乘积 PMF 的性质。有限项 n<r 或 n<2 的辅助点质量不改变极限，所有有意义的 n 均是原真实均匀图事件。证明比原文有限格点集逼近更强：以实际可和支配收敛和真实质量归一证明全 count space L1→0，统一控制任意联合事件概率。固定 Lean4.29.1/Mathlib5e932f97，来源、答案和公理重放见 JSONL。
