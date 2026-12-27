# 临界多祖先森林的完整联合弱极限

原文：第六章 **定理 6.1（存活棵数与总规模的联合极限）**，完整升级前批 `CriticalManyAncestor_SOURCE_INDEX.jsonl` 同一源对象的 partial 记录；保留旧记录作为历史边际证据，覆盖统计中不是两个对象。

- 在由 k 个真实独立根的原始标签空间所成有限乘积上，以实际第 m 代人数定义每个根的真实幸存指示及除以外尺度 n 的人数。两坐标分别求和得到 `critical_joint_forest_law`，其两个实际边际与原文幸存根数及前批的森林总规模精确对应。
- 对任意非负整数计数 Laplace 参数 p、非负实大小参数 q，`root_count_size_laplace_identity` 给出实际单根变换，`critical_joint_forest_laplace` 经独立有限乘积和积分严格给出 k 次幂。复用前批核验的移动代临界存活渐近、单根条件 Yaglom Laplace 变换及数学库 log(1+g) 幂极限，证明混合变换极限为 exp[ρ(exp(−p)/(1+atq)−1)]，ρ=x/(at)。
- 极限真实概率空间是 Mathlib Poisson 计数与无限 IID 指数流乘积概率空间；在其上定义可测 (J, Σ 前 J 项跳跃) 并推前。直接核验计数与整流独立、流内变量全族独立同分布、真实跳跃均值=率的倒数 at、有限前缀乘积变换和 Poisson 概率加权的精确混合变换。
- `square_mixed_moments_tendsto` 利用双坐标多项式代数分离点和 Stone–Weierstrass 稠密性，将所有非负整数混合矩收敛提升为全部有界连续函数积分收敛。自然数拓扑嵌入非负实数、两坐标 exp 变换拓扑嵌入紧方形，原空间中闭集是紧空间闭包原像，故经 Portmanteau 真正还原原来的 ℕ×非负实数联合弱收敛，而非只得紧变换。
- `critical_joint_forest_weak_limit` 即完整实际联合弱极限；另有 `critical_forest_survivor_count_weak_limit` 的实际 Poisson 边际结论和 `critical_joint_limit_zero_start` 的零起点退化 Dirac(0,0) 结论。极限总规模边际与上一批 W_t(x) 严格相同。无需假定两有限量独立，也无需预设极限或联合分布。采用混合 Laplace 矩而非原文的二项概率截尾证明路线，陈述原有完整结论全部覆盖。

Mathlib 已有 Poisson PMF、指数律、无限产品测度、独立性及有限限制和积分、Stone–Weierstrass、Portmanteau 等标准工具，未发现这一实际临界 Galton–Watson 多根森林联合极限定理。使用这些标准定理而不重复实现它们。

源索引固定提交 `60824fdc9169614e9c27d38686b90b4f7387a47f`，独立审查树 `083c09d9b60ecfa0da121702cf13f266519eb53b` 与当前第6章全文相同；与固定提交全文的差异仅无关例题6.3第31行。精确第9–19行及先行第7行三份均同字节。真实 Git 源和 book manifest locator 作精确定位（此对象无可用已有 Math Workspace anchor，不编造）；本次独立模块不修改旧索引、共享聚合入口和已发布模块。局部索引中的本条记录为同源对象最新完整证明，统计时只计一次。

未宣称本章后续例题或练习、跨时刻联合极限已证。
