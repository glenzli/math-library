# Approximation theory — Ch.37 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Lean 4.29.1, Mathlib 5e932f97. Ten source objects including all five paired exercise answers. Genuine positive operators on continuous functions, exact Riesz Borel measure representation and norm, actual central second moments and quantitative continuity modulus, interval and finite-dimensional compact Korovkin tests, all three nonredundancy counterexamples, real circle and periodic-function quotient, exact Bernstein moments and genuine finite binomial probability representation, weighted Jensen Hölder estimate. Exact source/answer spans and declarations in JSONL.

- 5–19 theorem h-dd32b25e6d62ca40: 任意实际正线性算子自动有界，精确算子范数等于 L1 的一致范数；每点 Riesz 非负测度总质量 L1，保持常数即为概率测度；中心二次矩非负且精确展开。 使用 Mathlib PositiveLinearMap、连续实函数空间及 mkContinuous，直接由次序不等式证明绝对值估计与范数上下界。真实 CompactlySupportedContinuousMap 正线性评估泛函通过 Riesz–Markov 构造 Borel 测度，精确积分、有限性、ENNReal 与实总质量及概率归一。实际距离平方中心矩、坐标展开和连续中心矩函数的一致范数等于其真实上确界。
- 23–45 theorem h-2079b80bfe939127: 实际单位区间连续函数模、任意正算子、任意 δ>0 的精确中心二次矩误差；保持常数下的 2ω(f,√D) 及 D=0 为恒等算子。 定义真正的连续模上确界并证明有界、非负以及整数等分线段和上取整的分段界。由实际距离的一次、二次矩与 L1，非负二次形式判别式证明 Cauchy–Schwarz，覆盖零质量；Riesz 积分已对应上一源对象。逐点应用正性得到等式误差上界，直接代入平方根和任意真实矩上界 D。D=0 以任意小一致连续包络证实恒等，再用 Riesz 唯一性得到实际每点测度为 Dirac。
- 47–63 theorem h-b3951ce519a6480b: 任意一列区间正线性算子，常数、一次、二次三个测试收敛等价于所有连续函数一致收敛；三个测试均不能无条件省略。 中心矩展开逐点误差界等价于一致上确界界，由紧空间一致连续性得到共同任意 ε 的二次距离包络、质量误差与中心矩误差合成，再用真实滤子极限证明结论，反向代入三个函数；明确构造端点线性插值、端点平方插值、加零点值三种正线性算子，各自两项精确而剩余项严格失败，且常值序列不趋恒等。
- 67–86 theorem h-a3eae8d81d56dcf7: 任意非空有限维真实欧氏紧子集上的正线性算子，只测试常数、每个坐标及平方模函数即可一致收敛；单位圆周仅需三个测试。 真实 EuclideanSpace ℝ (Fin d) 紧子集的连续坐标与平方模，实际欧氏距离平方展开、有限和中心矩上界及趋零。通用紧度量空间的任意 ε 二次距离包络完全不假定凸性，保留 L1−1 项并证明定量范数估计和一致收敛。单位范数条件使平方模函数为常数，实际圆周特例与周期参数单列在习题37.4。
- 88–98 theorem h-d55ae5d649f26b4c: 真实 Bernstein 正算子及其归一二项概率表示、三个测试的精确值、中心矩 x(1−x)/n，任意 n>0 的模界及由 Korovkin 判据所得一致收敛。 Mathlib Bernstein 多项式正权重构造实际正线性算子，实际 Fin(n+1) 二项概率质量 PMF、精确积分期望和归一权重，利用标准多项式矩恒等式、实际中心二次矩及分散上界。代入定量中心矩式得到正确模半径 1/(2√n)，独立证明三个测试的极限及 Korovkin 收敛，同时与标准 Mathlib 的一致逼近声明对应。
- 102–106 exercise h-b373a318fa50cca1: 常数保持正算子、中心矩一致上界 1/100、Lipschitz 常数五：一般界为 1，直接 Cauchy–Schwarz 界为 1/2。 实际连续模上确界受 5δ 控制，取 δ=1/10 由 37.1 代入，第二个估计直接对真实距离作用正算子，使用 Cauchy–Schwarz 及保持常数给 5√D。
- 108–112 exercise h-06c281021691e430: 实际一列正算子三个测试误差分别至多 1/n²、2/n、3/n；中心矩一致上界 7/n+1/n²，且每个连续函数一致逼近。 逐项真实中心矩公式及非负性，使用 n>0 的测试误差上界；三个真实实数序列趋于零、夹逼与一般 Korovkin 判据。
- 114–118 exercise h-a4ac5f2d95f9476d: 端点线性插值三个测试分别为 1,x,x，中心矩恰为 x(1−x)，实际中心矩上确界和二次函数一致误差都是 1/4，常值序列不收敛。 实际算子定义在主定理中复用，逐点矩展开，二次表达式最大值的上界和 x=1/2 处达到；真实连续中心矩范数和上确界等价，以及实际二次测试误差范数。常值序列的严格非收敛由已证一般引理与测试失败。
- 120–124 exercise h-d08a006bc6efd375: 实际单位圆周及任意实连续 2π 周期函数的三个测试，平方模恒等于1，参数化真实 cos、sin，所有函数一致趋向恒等。 构建真实 ℝ² 欧氏单位球面，证明紧性和非空，实际 cos/sin 参数化并证明满射。由严格有限维判据在两坐标上实例化，无需平方模的额外检验。具体复单位圆连续双射给同胚，通过 Mathlib AddCircle 真实商空间及 Periodic.lift，任意连续周期函数下降到该圆周，证明全实轴参数下的一致收敛。
- 126–130 exercise h-aa80059c2fbe9d22: 任意真实单位区间 Hölder 函数、A≥0、0<β≤1、n>0，Bernstein 误差不超过 A(4n)^{−β/2}。 使用真实归一二项权重，按实际有限概率空间期望的指数形式，Real.concaveOn_rpow 和有限加权 ConcaveOn.le_map_sum 的 Jensen 不等式，将 β 次距离矩压为中心二次矩的 β/2 次幂；结合 Hölder 原假设与 x(1−x)≤1/4，得到真实一致范数，准确保持无额外常数二。具体概率质量及积分在正文37.4 已证明。

Independent module; no shared-entry change.
