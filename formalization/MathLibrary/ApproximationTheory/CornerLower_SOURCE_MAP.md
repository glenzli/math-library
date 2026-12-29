# Approximation theory — Ch.56 exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Nine verified exact source-object groups including five paired exercises. Actual two-sided rational transformation, weighted logarithmic integral, complex roots with multiplicity, exact and independent coarse constants, sharp root-exponential scale. Frozen local dependencies reused; no shared-entry change.

- 5–29 theorem h-300c8fe7073da5d9: 真实二侧误差变换、多项式非零、严格正误差及尺度 Lebesgue 对数积分下界。 实际 p±Xq、非零及零误差矛盾、逐点比率、有限例外集合几乎处处，实际 integrableOn 与 log²(1/ε) 积分。
- 31–62 theorem h-dd3fff5e3651451c: 任意复根带权绝对对数积分≤π²/2，零根贡献零。 真实复范数两侧界、正核与对数单调及几乎处处比较，缩放 Jacobian、非负幂级数积分与 Basel 给精确常数。
- 64–81 theorem h-da4d5fb5464ebb82: 实际复根多重集因式分解，逐根绝对积分界，任意有理类误差与最佳误差 inf ≥ exp(-π√(N+1))。 复多项式映射与分裂，根按重数，有限零点集 a.e. 展开，实际积分可积性、次数和及 exp-log 比较；无需偶性或误差取到。
- 83–87 theorem h-4ab8e120ab62e287: 实际 E_N 两侧根指数界、log(1/E_N) 两侧精确量级和排除固定几何上界。 复用冻结 Ch55 真实构造上界与本章下界；真实正误差取对数，sqrt 增长与指数不能同时成立。
- 91–95 exercise h-665a67b83f0da40d: 二侧实际商比率在 ε≤x≤1 的上界，孤立零极点作为有限零测集。 精确分子分母误差与非零条件，几乎处处等式、对数可积性由实根/复根有限和证明。
- 97–101 exercise h-25bd27b4b0f9b026: 真实正轴核尺度变换、反演，非负 log 幂级数积分及奇次 Basel 精确求和。 换元 Jacobian 验证积分与可积性，非负项 ENNReal lintegral_tsum，逐项积分和偶/奇部分分解。
- 103–107 exercise h-080b8c72e2baf5dd: 不用 Basel：独立级数积分比较单根界8与粗误差 exp(-4√(N+1))。 有限平方倒数和望远镜比较≤2、已知 p-series 收敛，参数化同一积分核与逐根界，无需 Basel 数值；完整度数误差下界。
- 109–113 exercise h-206e9f21aaf6acce: 非等次数 p,q 的真实 p±Xq 次数≤max(p,q+1)，误差 exp(-π√max)。 实际乘 X 的次数增加和最大值限制，配合多重根总数、真实误差积分下界并取 exp。
- 115–119 exercise h-f824b1b7d4eba3e8: 明确几何上界导致 ηN≤log C+π√(N+1) 并矛盾；较慢根指数不被排斥。 从实际两界取 log，复用已冻结 Ch55 的根指数/指数速率极限，正系数和 sqrt 控制得 eventual contradiction；展示固定常数下两种根指数边界相容。
