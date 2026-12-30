# 《经典数论》来源对应

## 第一章　整除、素数与无穷性

第一批对应第一章《整除、素数与无穷性》及本章的五道配对题解。教材修订为 `83557766cc91383beb8d514e1de88083b5494b33`，核对使用 Lean 4.29.1 与清单中的 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。 [第一章](../../../books/classical-number-theory/01_divisibility_and_primes.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第一章)

| 状态 | 对象数 | 第一章原文编号 |
| --- | ---: | --- |
| `proved` | 10 | 正文 1.2、1.5、1.8、1.9、1.10、1.14，习题 1.2–1.5 |
| `mathlib` | 9 | 正文 1.1、1.3、1.4、1.6、1.7、1.11–1.13，习题 1.1 |
| `partial` | 0 | |

每道习题及其配对题解计为一个对象。五道题解的结论均已对照。习题 1.4 的声明显式构造由所有不超过上界的素数组成的有限表，再用素数无穷性从表外选取素数。习题 1.5 检查题解的阶乘见证和整段连续指标。

Lean 模块使用 `n.toNat.Prime` 表示整数 `n` 的素性，并证明它等价于原书的正因子刻画。索引记录教材和题解的行区间、整文件及区间的 SHA-256、语义复核和声明的传递公理。锚文稿保留各对象和题解的 Math Workspace 标识。 [Lean 模块](DivisibilityAndPrimes.lean) · [来源索引](../../source-anchors/book-classical-number-theory/SOURCE_INDEX.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/01-divisibility-and-primes.md)

从仓库根目录执行以下命令，构建本批模块和良序性条目所引用的 Mathlib 模块，然后复核索引。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.DivisibilityAndPrimes +Mathlib.Data.Int.LeastGreatest
python3 verify_sources.py --index source-anchors/book-classical-number-theory/SOURCE_INDEX.jsonl
```

来源索引的公理清单以 `#print axioms` 为准，允许的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。

## 第二章　算术函数与有限除数和

第二批对应十二个正文对象及五道习题和题解。来源固定于教材修订 `83557766cc91383beb8d514e1de88083b5494b33`。第二章与配答的文件内容在审阅时的主分支 `47fad0d66f6ae42180ace1af156e2242e43e3707` 上相同。 [第二章](../../../books/classical-number-theory/02_arithmetic_functions_and_divisor_sums.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第二章)

| 状态 | 对象数 | 第二章原文编号 |
| --- | ---: | --- |
| `proved` | 11 | 正文 2.1、2.2、2.5、2.9、2.10、2.12，习题 2.1–2.5 |
| `mathlib` | 6 | 正文 2.3、2.4、2.6–2.8、2.11 |
| `partial` | 0 | |

Lean 模块证明限制与零延拓互逆，以 `ArithmeticFunction ℝ` 表示任意正整数上的实值函数。有限卷积沿用 Mathlib，作前缀求和时用自然数商表示非负实数商的下取整。习题 2.3 将正约数按互补映射成对，固定点恰为整平方根。五道题解的答案均逐项核对。 [Lean 模块](ArithmeticFunctions.lean) · [来源索引](../../source-anchors/book-classical-number-theory/arithmetic-functions.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/02-arithmetic-functions.md)

从仓库根目录执行以下命令，在固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上复核第二章。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.ArithmeticFunctions +Mathlib.Algebra.Order.Floor.Semifield
python3 verify_sources.py --index source-anchors/book-classical-number-theory/arithmetic-functions.jsonl
```

## 第三章　调和和与算术函数的平均

第三批对应本章十个正文对象、习题 3.3 和 3.4 及其配答。原文取自 `83557766cc91383beb8d514e1de88083b5494b33`。 [第三章](../../../books/classical-number-theory/03_harmonic_sums_and_arithmetic_means.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第三章)

| 状态 | 对象数 | 第三章原文编号 |
| --- | ---: | --- |
| `proved` | 9 | 正文 3.1、3.3、3.4、3.6、3.7、3.9、3.10，习题 3.3、3.4 |
| `mathlib` | 3 | 正文 3.2、3.5、3.8 |
| `partial` | 0 | |

平均的截止点类型要求其严格为正。调和和的严格界依靠 Mathlib 中对数差序列的单调性，再与取整误差结合，得到原书的对数尺度与大 O 界。两个配答核对全部等号情形、区间计数公式和误差界，并验证正负两个实例。 [Lean 模块](HarmonicDivisorAverages.lean) · [来源索引](../../source-anchors/book-classical-number-theory/harmonic-divisor-averages.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/03-harmonic-divisor-averages.md)

从仓库根目录执行以下命令，在固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上复核本批。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.HarmonicDivisorAverages
python3 verify_sources.py --index source-anchors/book-classical-number-theory/harmonic-divisor-averages.jsonl
```

### 第三章习题补充

本批新证习题 3.1、3.2、3.5 及配答。第三章的十个正文对象和五道习题现均有来源记录。习题 3.1 保留单位区间上的倒数积分比较。习题 3.2 核对倒数平均的严格递减与平方根上界。习题 3.5 核对截断双计数、固定与变化上界的极限，以及全截断时的误差上界。 [补充来源索引](../../source-anchors/book-classical-number-theory/harmonic-average-exercises.jsonl) · [配答锚文稿](../../source-anchors/book-classical-number-theory/appendix-a-harmonic-average-exercises.md)

构建同一个 Lean 模块后，在 `formalization/` 目录一并复核第三章的两份索引。

```sh
python3 verify_sources.py \
  --index source-anchors/book-classical-number-theory/harmonic-divisor-averages.jsonl \
  --index source-anchors/book-classical-number-theory/harmonic-average-exercises.jsonl
```

## 第四章　整数幂和与有限差分

本批对应十个正文对象及五道习题和配答。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`。在审阅的主分支 `761a630e5b7720f2ccf71a910c3e1c7e63c33f61`，第四章和题解文件的内容相同。 [第四章](../../../books/classical-number-theory/04_power_sums_and_finite_differences.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第四章)

| 状态 | 对象数 | 第四章原文编号 |
| --- | ---: | --- |
| `proved` | 14 | 正文 4.1–4.6、4.8–4.10，习题 4.1–4.5 |
| `mathlib` | 1 | 正文 4.7 |
| `partial` | 0 | |

幂和以从一开始的底数表示，空和与零指数均有验证。幂和多项式按书中递推对指数归纳。序列差分和有限点评价复用 Mathlib。练习 4.2 从五次幂差得到四次幂和，练习 4.3 用第三次差分推到下一值，练习 4.5 用差分核对反射恒等式及零指数例外。 [Lean 模块](PowerSums.lean) · [来源索引](../../source-anchors/book-classical-number-theory/power-sums.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/04-power-sums.md)

从仓库根目录执行以下命令，在 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上单独构建并复核第四章。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PowerSums
python3 verify_sources.py --index source-anchors/book-classical-number-theory/power-sums.jsonl
```

## 第五章　双曲线分拆与约数和

本批对应七个正文对象与五道习题及配答。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`。本章和题解文件与审阅的主分支 `f8e58109240f54b264212145ebe8cd531537be27` 字节一致。 [第五章](../../../books/classical-number-theory/05_dirichlet_hyperbola_method.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第五章)

| 状态 | 对象数 | 第五章原文编号 |
| --- | ---: | --- |
| `proved` | 11 | 正文 5.1–5.6，习题 5.1–5.5 |
| `correction` | 1 | 例题 5.7 |
| `mathlib` | 0 | |
| `partial` | 0 | |

实数截止点下的约数总数用实际有序整点计数。证明平方根分拆、两个分界误差来源以及正整平方点处的精确边界。配题保留积分方法，得到 \(5\sqrt{x}\) 的一致误差界，并验证短区间的显式估计与极限。例题 5.7 的差式把前缀误写成未定义的 `D(N)`。来源索引记录此处勘误，并核对以 \(S(N)\) 表示前缀后的恒等式与 \(2\log 2\) 极限。 [Lean 模块](DirichletHyperbola.lean) · [来源索引](../../source-anchors/book-classical-number-theory/dirichlet-hyperbola.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/05-dirichlet-hyperbola.md)

从仓库根目录执行以下命令，在 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上单独构建并复核第五章。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.DirichletHyperbola
python3 verify_sources.py --index source-anchors/book-classical-number-theory/dirichlet-hyperbola.jsonl
```

## 第六章　莫比乌斯反演与无平方因子整数

本批对应十一个正文对象与五道习题及配答。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`。本章和题解文件与审阅的主分支 `d2d2266313a385c0a723f9c919bd010ca8bc15e5` 字节一致。 [第六章](../../../books/classical-number-theory/06_mobius_inversion_and_squarefree_count.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第六章)

| 状态 | 对象数 | 第六章原文编号 |
| --- | ---: | --- |
| `proved` | 12 | 例题 6.1、6.2，反例 6.1、6.2，定义 6.3，命题 6.2，定理 6.2，习题 6.1–6.5 |
| `mathlib` | 4 | 定义 6.1、6.2，命题 6.1，定理 6.1 |
| `partial` | 0 | |
| `correction` | 0 | |

无平方因子检验、莫比乌斯函数及反演直接复用 Mathlib。证明实数截止点的精确计数与平方根误差，系数由标准 Dirichlet 级数反演和巴塞尔求和给出。五道配题涵盖平方函数的反演、100 处的取整增量、唯一平方分解、有限素数乘积及正奇无平方因子数的误差。 [Lean 模块](MobiusSquarefree.lean) · [来源索引](../../source-anchors/book-classical-number-theory/mobius-squarefree.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/06-mobius-squarefree.md)

从仓库根目录执行以下命令，在 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上单独构建并复核第六章。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.MobiusSquarefree
python3 verify_sources.py --index source-anchors/book-classical-number-theory/mobius-squarefree.jsonl
```

## 第七章　互素格点、欧拉函数与 Farey 分数

本批对应八个正文对象与五道习题及配答。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`。本章和题解文件与审阅的主分支 `2b8992f0d18ed45997adffbe8c82a0709107922e` 字节一致。 [第七章](../../../books/classical-number-theory/07_coprime_lattice_points_and_farey_fractions.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第七章)

| 状态 | 对象数 | 第七章原文编号 |
| --- | ---: | --- |
| `proved` | 12 | 正文 7.2–7.8，习题 7.1–7.5 |
| `mathlib` | 1 | 定义 7.1 |
| `partial` | 0 | |
| `correction` | 0 | |

以实际有限矩形证明莫比乌斯精确计数和短边控制的相对误差，再由三角形反射得到欧拉函数平均量级。Farey 序列使用既约有理数，验证相邻判据、唯一中项插入及区间分布的一致误差。配答涵盖欧拉函数的两种计数、指定矩形、归一化前缀和、相邻间距求和及半区间反射。 [互素格点](CoprimeLattice.lean) · [Farey 序列](FareyFractions.lean) · [来源索引](../../source-anchors/book-classical-number-theory/farey-fractions.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/07-farey-fractions.md)

从仓库根目录执行以下命令，在 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上单独构建并复核第七章。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.FareyFractions
python3 verify_sources.py --index source-anchors/book-classical-number-theory/farey-fractions.jsonl
```

## 第八章　从中央二项式系数估计素数个数

本批对应七个正文对象与五道习题及配答。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`。本章和题解文件与审阅的主分支 `e1b78301f8f27ec21e97dc2f49f0af0c3f215476` 字节一致。 [第八章](../../../books/classical-number-theory/08_elementary_chebyshev_prime_bounds.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第八章)

| 状态 | 对象数 | 第八章原文编号 |
| --- | ---: | --- |
| `proved` | 10 | 正文 8.1–8.5，习题 8.1–8.5 |
| `mathlib` | 2 | 三种计数的定义、阶乘的素因子指数公式 |
| `partial` | 0 | |
| `correction` | 0 | |

用中央二项式系数证明原文的切比雪夫上下界，并核对三种计数归一化后趋于一的等价性。五道配答涵盖整数取整差、倍增区间、按指数分组的素幂余项、Mangoldt 前缀和以及素数倒数和。素数倒数和的常数由绝对收敛的误差积分给出。 [切比雪夫界](ChebyshevPrimeBounds.lean) · [Mertens 估计](PrimeMertensEstimates.lean) · [来源索引](../../source-anchors/book-classical-number-theory/chebyshev-prime-bounds.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/08-chebyshev-prime-bounds.md)

从仓库根目录执行以下命令，在 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上单独构建并复核第八章。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PrimeMertensEstimates
python3 verify_sources.py --index source-anchors/book-classical-number-theory/chebyshev-prime-bounds.jsonl
```

## 第九章　通常一个整数含有多少个不同的素因子

本批对应五个正文对象与五道习题及配答。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`。本章和题解文件与审阅的主分支 `a8acd6335741b387e369868da5ca6eb53886787b` 字节一致。 [第九章](../../../books/classical-number-theory/09_normal_order_of_prime_divisor_counts.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第九章)

| 状态 | 对象数 | 第九章原文编号 |
| --- | ---: | --- |
| `proved` | 10 | 两种计数及七十二的例子，式 (9.1)，定理 9.1，逐点中心的推论，命题 9.2，习题 9.1–9.5 |
| `mathlib` | 0 | |
| `partial` | 0 | |
| `correction` | 0 | |

沿用 Mathlib 的两种素因子计数和有限均值。由倍数表得到式 (9.1)、协方差和大小素因子的截断界，再用有限 Cauchy–Schwarz 证明均方与偏差比例。重复计数的两个矩界分别是一和七。固定素数的二阶矩用奇数权重的几何级数及支配收敛求极限。 [均匀采样](PrimeDivisorSampling.lean) · [重数估计](PrimeDivisorMultiplicity.lean) · [正常量级](PrimeDivisorNormalOrder.lean) · [来源索引](../../source-anchors/book-classical-number-theory/prime-divisor-normal-order.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/09-prime-divisor-normal-order.md)

从仓库根目录执行以下命令，在 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上单独构建并复核第九章。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PrimeDivisorNormalOrder
python3 verify_sources.py --index source-anchors/book-classical-number-theory/prime-divisor-normal-order.jsonl
```

## 第十章　素因子数的起伏为什么趋向高斯曲线

教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`。第十章和配答与审阅的主分支 `edf4054dd4b035b92d253ab2325e6ebab87ef8f1` 字节一致。 [第十章](../../../books/classical-number-theory/10_erdos_kac_by_truncated_moments.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第十章)

| 类别 | 对象数 | 原文对象 |
| --- | ---: | --- |
| 新证 | 10 | 截断中心和方差估计，式 (10.1)，中心化坐标矩，命题 10.1，定理 10.2，练习 10.1–10.5 |
| 定义 | 4 | 截断统计量，独立比较模型，截断标准化计数，两种未截断标准化计数 |
| Mathlib 精确复用 | 2 | 标准正态的分布函数及特征函数 |
| 本册精确复用 | 3 | 均匀样本与中心和倒数前缀，倍数频率与取整界，重复计数的二阶矩界 |
| 部分完成 | 0 | |
| 勘误 | 0 | |

有限 Bernoulli 积模型给出固定阶矩比较。独立中心和用单坐标有限差分建立矩递推，并用正态矩母函数核对极限矩。由特征函数的 Taylor 估计和 Mathlib 的 Lévy 收敛定理得到截断统计量的分布极限。控制遗漏计数、中心及尺度修正和重复计数后，得到两种素因子计数的 Erdős–Kac 定理。五道练习均按原文与配答逐项核对。 [Lean 入口](ErdosKac.lean) · [来源索引](../../source-anchors/book-classical-number-theory/erdos-kac.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/10-erdos-kac.md)

在 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上，从仓库根目录执行以下单目标复核。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.ErdosKac
python3 verify_sources.py --index source-anchors/book-classical-number-theory/erdos-kac.jsonl
```

## 第十一章　小数部分是不是真的把区间走匀了

本批核对定理 11.1–11.2、固定频率的几何和估计，以及练习 11.4–11.5。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`。第十一章与配答文件同审阅的主分支 `f461f34da5135e93d7f88769dc1d73526463aabc` 字节一致。 [第十一章](../../../books/classical-number-theory/11_weyl_criterion_and_torus_rotations.md) · [配对题解](../../../books/classical-number-theory/SOLUTIONS.md#第十一章)

| 类别 | 对象数 | 原文对象 |
| --- | ---: | --- |
| 新证 | 5 | 定理 11.1，定理 11.2，固定频率的几何和与上界，习题 11.4–11.5 |
| 定义 | 3 | 半开盒与均匀分布，单位周期的指数，线性环面绕行 |
| Mathlib 精确复用 | 1 | 环面三角多项式在连续函数空间的一致稠密性 |
| 本册精确复用 | 0 | |
| 部分完成 | 0 | |
| 勘误 | 0 | |

用实际的半开盒网格逼近连续函数，并用盒边界的零 Haar 测度处理反向推导。线性绕行的共振由整值相位刻画，换标量后得到有理线性无关的等价条件。练习 11.4 核对有限样本的余弦下界和无理步长的长期抵消。练习 11.5 核对等差取样的均匀分布和显式几何和上界。练习 11.2–11.3 的验证见本节补充记录。 [Weyl 判据](TorusWeyl.lean) · [线性绕行](TorusRotations.lean) · [来源索引](../../source-anchors/book-classical-number-theory/weyl-torus-rotations.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/11-weyl-torus-rotations.md)

在 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上，从仓库根目录执行以下单目标复核。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.TorusRotations
python3 verify_sources.py --index source-anchors/book-classical-number-theory/weyl-torus-rotations.jsonl
```

### 第十一章补充习题 11.2–11.3

这一批验证二维平方根绕行的均匀分布，以及两个无理边缘均匀而联合分布失效的例子。练习 11.2 通过平方排除整值频率关系，再应用线性绕行定理。练习 11.3 验证原频率的相位、任意连续三项抵消及均值极限，三倍频率在任何正样本量下的均值均为一。两题均已核对原文和配答。练习 11.1 的验证见下节。 [Lean 模块](TorusRotationExamples.lean) · [来源索引](../../source-anchors/book-classical-number-theory/torus-rotation-examples.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/appendix-b-torus-rotation-examples.md)

原文和配答固定于 `83557766cc91383beb8d514e1de88083b5494b33`，与审阅的主分支 `ae3738f9031b33a8a8db5289783037b5bcdb8b55` 字节一致。本批新证两道配题，部分完成零项。沿用定理 11.1–11.2 与一维无理绕行结论。工具链沿用本章的 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.TorusRotationExamples
python3 verify_sources.py --index source-anchors/book-classical-number-theory/torus-rotation-examples.jsonl
```

### 第十一章补充习题 11.1

对步长 \(2/7\)、初相位 \(1/14\) 的圆周绕行，证明任意连续七项的代表恰为七个奇数分子除以十四。半开区间 \([0,1/2)\) 每七项含三项。有限前缀的频率与 \(3/7\) 的偏差至多为 \(6/N\)，因而频率趋于 \(3/7\)。频率七的单项与任意非空样本的均值均为 \(-1\)。 [Lean 模块](SevenResidueRotation.lean) · [原题](../../../books/classical-number-theory/11_weyl_criterion_and_torus_rotations.md) · [配答](../../../books/classical-number-theory/SOLUTIONS.md#第十一章) · [来源索引](../../source-anchors/book-classical-number-theory/seven-residue-rotation.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/appendix-c-seven-residue-rotation.md)

本批新证一道配题，部分完成零项。沿用已验证的线性绕行、盒频率和 Fourier 均值。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`。原文和配答与审阅的主分支 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 字节一致。工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.SevenResidueRotation
python3 verify_sources.py --index source-anchors/book-classical-number-theory/seven-residue-rotation.jsonl
```

### 第十二章引理 12.1 与习题 12.2

引理 12.1 证明，若所有固定正移位的截断相关均值趋于零，则模至多为一的复数列的均值趋于零。相关和从 \(1\) 到 \(N-h\)，并以 \(N\) 归一化。形式化证明比较固定移位均值，以边界误差连接截断相关与完整相关，再用 Cauchy–Schwarz 控制固定窗口的平均。习题 12.2 证明二次相位模一后以十二为一个周期，且第十二 Fourier 频率在任意非空样本上的平均恒为 \(e(12\sqrt2)\)，模为一。 [Lean 模块](WeylDifferencing.lean) · [原文与习题](../../../books/classical-number-theory/12_polynomial_equidistribution_and_leading_digits.md) · [配答](../../../books/classical-number-theory/SOLUTIONS.md#第十二章) · [来源索引](../../source-anchors/book-classical-number-theory/weyl-differencing.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/12-weyl-differencing.md)

本批新证引理与配题各一项。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`，与核对的主分支 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 中的原文与配答字节一致。工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.WeylDifferencing
python3 verify_sources.py --index source-anchors/book-classical-number-theory/weyl-differencing.jsonl
```

### 第十二章习题 12.1 和 12.3

习题 12.1 沿 \(n=6m+r\) 展开三次项，消去三个整数项。剩余二次项的首项系数为 \(36\sqrt2\)。各剩余类都均匀分布，完整块分解与有界余项给出原序列的均匀分布。习题 12.3 的线性和平方相位联合均匀。相差常数的两个线性相位各自均匀，频率 \((1,-1)\) 的平均恒为 \(e(-\sqrt2)\)，由此证明联合分布不均匀。两题共用无理二次相位的指数平均引理，该引理由移位相关引理和线性相位平均推出。 [Lean 模块](PolynomialTorusOrbits.lean) · [原题](../../../books/classical-number-theory/12_polynomial_equidistribution_and_leading_digits.md) · [配答](../../../books/classical-number-theory/SOLUTIONS.md#第十二章) · [来源索引](../../source-anchors/book-classical-number-theory/polynomial-torus-orbits.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/appendix-d-polynomial-torus-orbits.md)

本批新证两道配题。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`，与核对的主分支 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 中的题面和配答字节一致。工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PolynomialTorusOrbits
python3 verify_sources.py --index source-anchors/book-classical-number-theory/polynomial-torus-orbits.jsonl
```

### 第十二章习题 12.4 和 12.5

习题 12.4 用十进制整数区间定义实际前缀，并验证它与尾数半开区间的对应。由 \(\log_{10}2\) 的无理性和二次相位均匀分布，证明 \(2^{n^2}\) 的前缀 \(12\) 与 \(90\) 的渐近频率分别为 \(\log_{10}(13/12)\) 和 \(\log_{10}(91/90)\)，前者较大。习题 12.5 精确展开固定移位差。三次系数无理时，应用无理二次相位的平均与移位相关引理；三次系数有理且二次系数无理时，按三次系数的分母分组，消去整数项并合并各剩余类。两种情形的每个非零 Weyl 平均均趋零。 [首两位数字 Lean 模块](PolynomialLeadingDigits.lean) · [三次相位 Lean 证明](PolynomialTorusOrbits.lean) · [原题](../../../books/classical-number-theory/12_polynomial_equidistribution_and_leading_digits.md) · [配答](../../../books/classical-number-theory/SOLUTIONS.md#第十二章) · [来源索引](../../source-anchors/book-classical-number-theory/cubic-weyl-and-leading-digits.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/appendix-e-cubic-weyl-and-leading-digits.md)

本批新证两道配题。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`，与核对的主分支 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 中的题面和配答字节一致。工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PolynomialLeadingDigits
python3 verify_sources.py --index source-anchors/book-classical-number-theory/cubic-weyl-and-leading-digits.jsonl
```

### 第十二章第 12.3 节首位数字判据与频率

对任意正实数 \(x\)，将 \(\log_{10}x\) 分成整数部和小数部，得到十进制尺度与尾数。首位数字 \(d\) 等价于对数小数部分落入 \([\log_{10}d,\log_{10}(d+1))\)。对任意十进制对数小数部分均匀的正数列，该区间的长度便是首位数字的渐近频率 \(\log_{10}(1+1/d)\)。复用 \(2^{n^2}\) 的对数相位均匀分布，得到它的全部九个首位数字的频率。 [Lean 模块](PolynomialLeadingDigits.lean) · [原文](../../../books/classical-number-theory/12_polynomial_equidistribution_and_leading_digits.md) · [来源索引](../../source-anchors/book-classical-number-theory/first-significant-decimal-digits.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/appendix-f-first-significant-decimal-digits.md)

本批新证首位数字判据与频率结论两项。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`，与核对的主分支 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 的第十二章原文一致。工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.PolynomialLeadingDigits
python3 verify_sources.py --index source-anchors/book-classical-number-theory/first-significant-decimal-digits.jsonl
```

### 第十三章习题 13.1 和 13.2

习题 13.1 验证 \(\sqrt2\) 在第一次取整与倒数之后达到固定全商 \(1+\sqrt2\)，由此得到无限连分数 \([1;2,2,\ldots]\)。前四个渐近分数为 \(1,3/2,7/5,17/12\)，平方比较给出下、上、下、上的方向。习题 13.2 验证 \(17/12\) 的全商依次为 \(17/12,12/5,5/2,2\)。标准展开 \([1;2,2,2]\) 和另一展开 \([1;2,2,1,1]\) 的末项渐近分数同为 \(17/12\)。两题沿用 Mathlib 的连分数计算与渐近分数递推。 [Lean 模块](ContinuedFractionExamples.lean) · [原题](../../../books/classical-number-theory/13_continued_fractions_convergents_and_cylinder_intervals.md) · [配答](../../../books/classical-number-theory/SOLUTIONS.md#第十三章) · [来源索引](../../source-anchors/book-classical-number-theory/continued-fraction-examples.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/appendix-g-continued-fraction-examples.md)

本批新证两道配题。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`，与核对的主分支 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 中的题面和配答字节一致。工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.ContinuedFractionExamples
python3 verify_sources.py --index source-anchors/book-classical-number-theory/continued-fraction-examples.jsonl
```

### 第十三章习题 13.3 和 13.4

习题 13.3 验证前缀 \([0;2,1]\) 的三个渐近分数 \(0,1/2,1/3\) 与两个端点。通过取整与倒数条件，证明无理数具有这个前缀当且仅当其落在 \((1/3,2/5)\) 中。区间长度为 \(1/15\)，\(\sqrt2/4\) 确实属于这个区间。习题 13.4 直接沿用 Mathlib 的 Fibonacci 分母下界。误差的无理性排除了有理上界处的等号，得到严格的 \(1/(F_{j+1}F_{j+2})\) 误差界。另验证首步相等的充要条件与后续分母严格增长。 [Lean 模块](ContinuedFractionBounds.lean) · [原题](../../../books/classical-number-theory/13_continued_fractions_convergents_and_cylinder_intervals.md) · [配答](../../../books/classical-number-theory/SOLUTIONS.md#第十三章) · [来源索引](../../source-anchors/book-classical-number-theory/continued-fraction-bounds.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/appendix-h-continued-fraction-bounds.md)

本批新证两道配题。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`，与核对的主分支 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 中的题面与配答字节一致。工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.ContinuedFractionBounds
python3 verify_sources.py --index source-anchors/book-classical-number-theory/continued-fraction-bounds.jsonl
```

### 第十三章定理 13.2 和习题 13.5

定理 13.2 将教材中的全商递推与 Mathlib 的取整流逐项对应，从而验证全商表示和带符号的精确误差式。分母递推给出两个严格误差界，误差符号给出偶下奇上的夹逼，Mathlib 的收敛定理给出两侧各自的极限。习题 13.5 验证 \(-\sqrt2\) 的首四个部分商 \(-2,1,1,2\) 与相应渐近分数 \(-2,-1,-3/2,-7/5\)，并应用一般定理得到负输入的奇偶夹逼。 [Lean 模块](ContinuedFractionError.lean) · [原文与原题](../../../books/classical-number-theory/13_continued_fractions_convergents_and_cylinder_intervals.md) · [配答](../../../books/classical-number-theory/SOLUTIONS.md#第十三章) · [来源索引](../../source-anchors/book-classical-number-theory/continued-fraction-error.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/appendix-i-continued-fraction-error.md)

本批新证正文定理与配题各一项。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`，与核对的主分支 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 中的原文与配答字节一致。工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.ContinuedFractionError
python3 verify_sources.py --index source-anchors/book-classical-number-theory/continued-fraction-error.jsonl
```

### 第十三章命题 13.1 与相邻渐近分数的间距

命题 13.1 沿用 Mathlib 的直接有限求值与渐近分数递推的等价，并核对教材下标下的初值、递推与行列式符号。递推所得的分子和分母是整数。行列式给出整数 Bézout 系数，故正分母的表示已约成最简。分母首项为一，第二项至少为一，随后严格增长并趋于无限。第 13.2 节的相邻间距公式由同一个行列式得到，距离恰为 \(1/(q_jq_{j+1})\)。 [Lean 模块](ContinuedFractionError.lean) · [原文](../../../books/classical-number-theory/13_continued_fractions_convergents_and_cylinder_intervals.md) · [来源索引](../../source-anchors/book-classical-number-theory/continued-fraction-recurrence.jsonl) · [锚文稿](../../source-anchors/book-classical-number-theory/appendix-j-continued-fraction-recurrence.md)

本批新证两个正文对象。教材固定于 `83557766cc91383beb8d514e1de88083b5494b33`，与核对的主分支 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 中的原文字节一致。工具链为 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。

```sh
cd formalization
lake build MathLibrary.ClassicalNumberTheory.ContinuedFractionError
python3 verify_sources.py --index source-anchors/book-classical-number-theory/continued-fraction-recurrence.jsonl
```
