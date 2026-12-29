# 推论15.2：真实最大树余量尺寸 profile 全状态总变差

固定来源 94466375a9a2e94e036f5cdb2c0dba56e2fa58df；原22–32、背景7–20，锚 h-4d99ff5b51f5d858。唯一独立推论完整 proved。

| 真义务 | Lean |
| --- | --- |
| 真实分区尺度及任一最大块删除，与 R_n 相容 | forestSizeProfile_apply, forestSizeProfile_total, forestRemainderProfile_any_largest, forestRemainderProfile_total |
| 真实指定多重块尺度纤维，选真实标记块双射、递推与强归纳计数 | forestProfileMark_card, forestProfile_mark_recurrence, forestProfileScaled_eq_weight |
| 真图事件双射及 n>2s 实际概率 | forestRemainderProfileEventEquiv, forestRemainderProfile_count_scaled, forestRemainderProfilePMF_exact |
| 全 Finsupp 真归一、实际概率质量及点概率极限 | profileProduct_total, forestSmallTreeRate_total, forestSmallTreeLimitMass_hasSum, forestSmallTreeLimitPMF, forestRemainderProfilePMF_pointwise |
| 任意有限坐标集同余量支撑双射，真实边缘为独立 Poisson 乘积 | profileRestrictionEquiv, profileProduct_outside_total, forestSmallTreeLimit_restriction_mass, forestSmallTreeMarginal_exact, forestSmallTreeProfile_finite_support |
| 全部有限支撑状态的真总变差 | forestSmallTreeTotalVariation, forestSmallTreeTotalVariation_limit |

固定已有真实森林图和渐近、精确复用已有有限向量乘积及 Mathlib PoissonPMF，不重复标准结果。按负载约束只运行目标 strict 内核、实际公理和固定来源核验，不重跑全项目依赖图。
