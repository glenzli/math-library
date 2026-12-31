# 《随机控制》Lean 核对

前八章使用 Git 修订 `83557766cc91383beb8d514e1de88083b5494b33`，第九章起使用 `6f4b415d6c45dd7d20e41ce8e4eee7ab393280f4`。两处书册树均为 `0f37e2ce272456dfd526ce9be38163de4c189465`。索引保留原文及配对题解的闭行区间、文件和区间 SHA-256、原题答标识及 Lean 声明的传递公理。 [逐对象索引](SOURCE_INDEX.jsonl)

| 原对象 | 新证明或构造 | 全部复用 Mathlib | 部分匹配 |
| --- | ---: | ---: | ---: |
| 第一章的 10 个编号对象 | 10 | 0 | 0 |
| 第二章的 10 个编号对象及截断尾界、折扣算子 | 12 | 0 | 0 |
| 第三章的期望账本及全部 10 个编号对象 | 11 | 0 | 0 |
| 第四章的平均成本定义及全部 10 个编号对象 | 11 | 0 | 0 |
| 第五章的全部 8 个编号对象 | 8 | 0 | 0 |
| 第五章的有限后验模型和有限步条件成本定义 | 2 | 0 | 0 |
| 第六章的全部 9 个编号对象与正文式（6.5） | 10 | 0 | 0 |
| 第六章的确定性策略树与折扣成本区间宽度定义 | 2 | 0 | 0 |
| 第七章的全部 8 个编号对象 | 8 | 0 | 0 |
| 第七章的折扣占用量与原对偶可行性、目标定义 | 2 | 0 | 0 |
| 第八章的有限相对熵与 Gibbs 分布、正则 Bellman 更新定义 | 2 | 0 | 0 |
| 第八章的变分恒等式（8.1）及唯一极小分布 | 1 | 0 | 0 |
| 第八章的收缩与最优性命题 8.1、价值界（8.3） | 2 | 0 | 0 |
| 第八章的平稳归一化正则成本定义 | 1 | 0 | 0 |
| 第八章的加权相对熵差额（8.4）与一状态例 | 2 | 0 | 0 |
| 第八章的练习 8.1 至 8.5 | 5 | 0 | 0 |
| 第九章的 8 个编号对象、闭类进入尾界、周期反例和吸收投影定义 | 11 | 0 | 0 |
| 第十章的 7 个编号对象及 5 项正文结果 | 12 | 0 | 0 |
| 第十一章的指数确定等价、例 11.1、定理 11.2、命题 11.3 及习题 11.1、11.3 至 11.5 | 8 | 0 | 0 |

## 第一章　有限期模型

核对本章全部编号对象与五份题解。 [正文](../../../books/stochastic-control/01_introduction_to_stochastic_control.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第一章) · [来源锚](../../source-anchors/book-stochastic-control/01-finite-horizon.md)

用阶段列表表示时变转移和动作集，列表的任意后缀表示从对应时刻出发。策略树为每个可行动作与下一状态保留各自的后续策略。对记录概率展开动作和转移的乘积，核对总质量、动作边缘、给定正质量历史和动作的条件转移，以及累计成本的期望。空阶段列表对应终端，策略仍可在零概率历史上指定规则。 [FiniteHorizon.lean](FiniteHorizon.lean)

每一步的最小值由有限非空动作集取得。任意逐步取到最小值的确定性 Markov 表，在所有状态和阶段的起点都达到最优价值。累积 Bellman 差的期望给出任意历史策略的最优性差值，只在可达历史的正概率动作上要求差值为零。 [FiniteHorizon.lean](FiniteHorizon.lean)

维护模型核对迟修规则、各轮价值、直接期望账本、首轮费用阈值、事先混合与反馈的比较，以及改动不可达历史的后果。 [Maintenance.lean](Maintenance.lean)

公平位例子通过动作与随机位的联合质量核对观察顺序改变后的条件概率，并分别求出两个信息条件下的最优成本。读数练习构造保留初始位的两坐标状态，核对重置与末轮的点质量转移，并用两段正概率历史排除仅依赖当前读数的转移行。对每个记忆策略都计算实际期望，对仅用当前读数的策略给出任意混合概率的实现和统一的最优值。 [Information.lean](Information.lean)

可数动作练习用自然数从零起计，动作费用为相应的正整数倒数。概率总和与费用期望用非负部分和的最小上界表示，有限部分的期望均以一为上界。正质量原子给出严格正的期望费用，指定分母则给出任意精度的确定性近似。 [CountableActions.lean](CountableActions.lean)

## 第二章　折扣模型

核对本章全部编号对象、五份配对题解及截断尾界与折扣 Bellman 算子。 [正文](../../../books/stochastic-control/02_discounted_infinite_horizon_control.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第二章) · [来源锚](../../source-anchors/book-stochastic-control/02-discounted-control.md)

使用有限最大范数验证两个算子的收缩界。存在性由保序算子在有界盒内的次解取逐坐标上确界得到，收缩给出唯一性、迭代收敛和余差证书。 [DiscountedBellman.lean](DiscountedBellman.lean)

任意历史策略由每段已观察历史上的动作分布给出，折扣截断用第一章的有限记录期望实现。较长记录投影到前缀后的分布与短记录相同。对实际截断序列证明一致尾界，再由终端试算值和尾界消去剩余项，验证所有历史策略的下界、平稳表的同时最优性和近似贪心损失。 [DiscountedPolicies.lean](DiscountedPolicies.lean)

两个一状态模型分别核对余差证书的精确性，以及折扣为一时不动点存在性和唯一性的失效。 [DiscountedExamples.lean](DiscountedExamples.lean)

抬高运行费用时，用可逆的历史映射对应所有策略。核对逐策略的无限成本平移、最优策略集合、Bellman 不动点及各状态的最小动作。 [DiscountedCostShift.lean](DiscountedCostShift.lean)

无限期维护模型中，好设备唯一的动作免费运行，坏设备可以等待或维修。一般故障率和折扣下的维修阈值、两支价值与边界情形均由实际 Bellman 方程验证，并专门核对算例给出的阈值三。 [DiscountedMaintenance.lean](DiscountedMaintenance.lean)

三状态模型核对零续值贪心规则的实际成本十、真正的最优成本二，以及任意起始混合的成本公式。 [DiscountedGreedyExample.lean](DiscountedGreedyExample.lean)

## 第三章　平均成本和 Poisson 方程

本章已核对固定规则的期望账本、引理 3.1、定理 3.2、例 3.3、推论 3.4、命题 3.5，以及练习 3.1 至 3.5 与配对题解。 [正文](../../../books/stochastic-control/03_average_cost_poisson_equation.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第三章) · [来源锚](../../source-anchors/book-stochastic-control/03-poisson-equation.md)

真实有限转移核用非负、归一化的概率行表示。转移幂为实际有限步分布，固定平稳随机规则混合动作行后得到链，状态成本账本与原动作成本的期望一致。 [FiniteChain.lean](FiniteChain.lean)

最大值沿正概率转移幂传播，给出常数的调和核。在指定参考状态的值上加上常数校正后，Poisson 映射成为有限维线性等价。由其逆构造正的平均成本泛函，核对平稳概率的存在、唯一及逐态正性。相对值的两种规范化、有限期账本恒等式、跨度误差界与期望平均收敛均有独立声明。 [PoissonEquation.lean](PoissonEquation.lean)

周期算例核对余账振荡与期望平均收敛可同时发生。练习 3.1 核对两步转移概率、端点余账和直接期望，练习 3.3 核对仿射费用和势差项的实际作用。 [PoissonExamples.lean](PoissonExamples.lean)

把有限转移行转换为概率测度，用 Ionescu–Tulcea 构造从任意初态开始的无限路径律。给定完整历史的条件期望和路径端点式给出 Poisson 鞅。用增量正交得到二阶矩界，经平方子列上的 Chebyshev 与 Borel–Cantelli，再以有界增量补齐整个序列，核对推论 3.4 的逐起点几乎必然收敛。 [MarkovPath.lean](MarkovPath.lean) · [MarkovPathAverage.lean](MarkovPathAverage.lean)

用唯一动作的策略实现固定链的折扣期望，并逐项核对有限折扣和。命题 3.5 对中心化相对值再求一次 Poisson 解，由精确折扣恒等式得到随 $1-\beta$ 线性衰减的统一误差界。三个极限同时对所有状态及参考状态成立。 [MarkovDiscountLimit.lean](MarkovDiscountLimit.lean)

练习 3.2 从实际三状态循环核计算三个余类的期望余账，按三个阶段一组求出折扣级数的闭式。练习 3.4 验证从三个起点出发的期望平均。以第一次转移的两点概率空间表示从瞬态起点出发的整条路径，逐路径求极限并计算其分布。分别在两个吸收态处使用 Poisson 方程排除共同常数。 [MarkovAverageExamples.lean](MarkovAverageExamples.lean)

练习 3.5 在实际路径测度下验证任意有限组正时刻状态的乘积分布。核对平均的精确期望和 Mathlib 方差，独立用相对值的端点公式复核期望，并证明标准差乘以轮数的平方根趋于二。 [FairChainVariance.lean](FairChainVariance.lean)

## 第四章　平均 Bellman 方程和跨度收缩

已核对平均期望成本及 Bellman 方程、命题 4.1、引理 4.2、定理 4.3、例 4.4、命题 4.5，以及五道练习和配对题解。 [正文](../../../books/stochastic-control/04_average_bellman_span_contraction.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第四章) · [来源锚](../../source-anchors/book-stochastic-control/04-relative-value-iteration.md)

令折扣因子为一的有限历史期望与实际无折扣总成本相等。任意随机历史策略满足下端点证书，支持在最小动作上的策略还满足上端点证书。平均 Bellman 方程给出每个起点的最优值，以及贪心表的实际期望平均极限。 [AverageBellman.lean](AverageBellman.lean)

共同小化给出非负余行和统一的期望区间，取有限最小值后保留该区间，从而控制 Bellman 差的跨度。参考状态归零后，跨度与最大范数相互控制。对某个有限次迭代应用最大范数下的收缩映射定理，得到原相对 Bellman 算子的唯一归零不动点。精确迭代误差、试算余差界、贪心损失以及式（4.5）的折扣偏差均逐项验证。 [SpanBellman.lean](SpanBellman.lean) · [RelativeValueIteration.lean](RelativeValueIteration.lean)

相同转移行的算例从任意初值一步达到精确解，并核对偏差 $(0,-3)$ 与平均值 $-1/4$。确定性交换的两态算例验证公共小化不成立、归零解为 $(0,1)$，以及零初值迭代在两个向量之间交替。 [RelativeValueExamples.lean](RelativeValueExamples.lean)

对两态参数模型验证逐行小化、平均成本阈值 $10/3$、各固定动作表的实际期望平均以及全历史策略中的最优值。取 $k=3$，核对首轮试算的余差区间、跨度证书与精确误差，并由最优折扣方程得出阈值 $4/5$、半折扣价值向量与归一化极限。对三态模型逐行核对原转移概率，验证候选表的归零偏差、最小动作及从每个起点的最优值。 [FiniteAverageNumerical.lean](FiniteAverageNumerical.lean)

## 第五章　有限隐藏状态的后验更新

已核对两个定义、命题 5.1、定理 5.2、例 5.3，以及五道练习和配对题解。 [正文](../../../books/stochastic-control/05_partial_observation_and_belief_state.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第五章) · [来源锚](../../source-anchors/book-stochastic-control/05-posterior-belief.md)

随机动作律以公开历史为输入。乘上实际联合转移行并对先前隐藏状态求和，得到下一隐藏状态和扩展公开历史的联合质量；对整个历史空间求和得到一。给定正概率的历史和动作，动作质量因子约去，得到真实观测条件概率。支持上的正概率扩展历史由 Bayes 更新给出，而按观测概率平均的后验还原预测边缘。 [BeliefKernel.lean](BeliefKernel.lean)

有限策略树根据已发生的动作和观测继续分支。用同一联合转移行计算完整路径质量及有限折扣期望，核对期望续接项中的观测权重。两态完美观测例中，只改变零概率分支下的规则时，完整路径分布和期望成本均相同。 [BeliefPolicyCost.lean](BeliefPolicyCost.lean) · [BeliefExamples.lean](BeliefExamples.lean)

在三态例中，两条从正侧逼近的先验路径给出不同的后验极限。概率向量与标准紧单纯形同胚。用连续续接值的统一界控制加权项，并证明它在观测概率为零处连续取零。两态预测例中的观测概率、后验和边缘还原均由实际联合概率行算出。 [BeliefContinuity.lean](BeliefContinuity.lean) · [BeliefExamples.lean](BeliefExamples.lean)

路径账本逐项计入当前状态的实际成本与末端折扣。对实际路径分布取均值，得到策略树的期望递推。Bellman 值是所有随机观察历史策略中的最小值，并由按先验选择有限序列中第一个最小动作的确定规则达到。给定正概率历史的实际最优条件成本只取决于信念和剩余时域。续接项在零质量分支连续取零，逐层最小值连续，按固定顺序选动作是可测的。 [BeliefTraceLedger.lean](BeliefTraceLedger.lean) · [BeliefBellman.lean](BeliefBellman.lean)

粗核对映到同一粗观测的联合质量求和。细策略逐层套用观测映射并执行给定粗策略，完整的状态、动作和粗观测路径分布保持一致，因此期望成本相等。常数粗化的两态例中，细模型和粗模型的最优值分别是 $1/3$ 和 $1$。噪声观测、零费用精确观测和收费比较均在实际联合概率行与两步最优值上核对。 [BeliefCoarsening.lean](BeliefCoarsening.lean) · [BeliefObservationValue.lean](BeliefObservationValue.lean)

## 第六章　策略树、成本下包络与网格误差

已核对本章全部 9 个编号对象、五份配对题解、三个定义和正文式（6.5）。其中有限总变差定义为本地精确复用。 [正文](../../../books/stochastic-control/06_policy_trees_alpha_vectors_and_belief_error.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第六章) · [来源锚](../../source-anchors/book-stochastic-control/06-alpha-vectors.md)

每个确定树通过其实际期望得到状态成本向量。按根动作和逐观测子向量生成下一层的有限向量集，并核对基数上界。逐状态期望与贝叶斯加权一致，有限下包络等于所有随机观察历史策略的最优值。各最小区域是单纯形与有限个线性半空间的交，值在其中等于同一条线性函数。最大化约定对应上包络。 [BeliefAlpha.lean](BeliefAlpha.lean)

剪去单个向量的条件由紧单纯形上达到的最大间隔给出。负或零间隔时，移除该项保持每个先验的原值。正间隔给出该项严格优于所有剩余向量的先验。练习 6.2 的两个常数候选分别给出 $-1/5$ 和 $1/5$ 的精确间隔。 [BeliefPruning.lean](BeliefPruning.lean)

不改变隐藏状态的观测在期望上保持先验，有限下包络给出 Jensen 比较。所有支持上的后验共享最小区域时，两边取等。两态算例直接计算实际两步树的四个有观测向量与两个无观测向量，核对费用 $1/8$ 时的严格区间 $(3/20,5/12)$ 和两端平局。 [BeliefAlphaExamples.lean](BeliefAlphaExamples.lean)

所有树的真实折扣期望落在统一成本区间内。复用有限信念差的正、负质量公式，将区间宽度乘总变差得到值函数的统一界。两态状态保持模型在任意两张不同先验上取等。对保持状态的读数，将这一界按观测概率取期望，得到信息节省的上界及确定收费的排除判据。 [TotalVariation.lean](../StochasticProcesses/TotalVariation.lean) · [BeliefVariation.lean](BeliefVariation.lean)

网格投影保持网格点；Bellman 算子对统一误差的放大因子至多为折扣。逐层比较投影前后的精确值和前一轮的近似表，得到全单纯形上的误差递推与式（6.6）。双态六点网格按最近点舍入，等距时取较大网格点。前两步值表误差分别至多为 $2/5$ 和 $7/10$。另一个满足相同区间的抽象双态模型中，按投影后的值选动作会反转排序，实际执行损失严格超过 $7/10$。 [BeliefGrid.lean](BeliefGrid.lean) · [BeliefGridExamples.lean](BeliefGridExamples.lean)

## 第七章　折扣占用与流平衡

核对定理 7.1、7.2，例题 7.3，练习 7.1 至 7.5 与五份配对题解。另索引几何观测给出的占用量定义，以及原问题和对偶的可行性与目标定义。 [正文](../../../books/stochastic-control/07_discounted_occupations_and_linear_programming.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第七章) · [来源锚](../../source-anchors/book-stochastic-control/07-discounted-occupations.md)

用完整历史策略的实际逐时状态—动作联合律定义占用量。对转移流递推作归一化几何加权，分离时刻零得到前向流平衡，再用随机核转置的 ℓ¹ 非扩张性证明逆构造。平稳随机规则逐格复现原表；成本与真实无限折扣期望按 $1-\beta$ 归一。 [DiscountedOccupation.lean](DiscountedOccupation.lean)

流方程与价值向量配对，得到原成本减对偶值等于占用加权的 Bellman 松弛。实际确定贪心策略和 Bellman 不动点取得相同的最优目标，任意可行搭配的差额上界该表的成本损失。按统一残差下移价值后得到可行向量和精确下界。 [DiscountedOccupationDual.lean](DiscountedOccupationDual.lean)

对于书中的两态过程，形式化求出两条真实策略的占用表、成本及对偶差额。把吸收状态成本从三改成二，逐格验证零松弛，由此核对任意平稳混合的最优性。 [DiscountedOccupationExamples.lean](DiscountedOccupationExamples.lean)

先留一轮再移动的真实逐时联合律在时刻零、时刻一和之后分别集中于三个可行格。用折扣尾和及平稳规则的流平衡独立算出同表，两条规则的归一化成本均为 $5/4$。整段混合按同一个初始选择器混合两条真实逐时联合律，折扣占用与该有限混合交换。在几何时间观测到首状态时，两条规则的条件权重均为 $1/2$，相同概率的平稳规则复现该表。用初始选择概率逐轮重抽会产生不同的占用量。 [DiscountedOccupationExamples.lean](DiscountedOccupationExamples.lean)

全支撑的初始分布使可行占用的每一行都有正总量。零对偶差额使最优表的正占用格只落在 Bellman 取小动作上，按行恢复的平稳随机规则因而在所有起点达到最优值。对于两个互不转移的状态，始终在第二态选成本一的自循环，从第一态出发仍达到最优成本零，从第二态出发则严格劣于零成本自循环。 [DiscountedOccupationSupport.lean](DiscountedOccupationSupport.lean)

## 第八章　相对熵正则 Bellman 更新

核对全支撑基准下的有限相对熵与 Gibbs 分布、式（8.1）和（8.2）、命题 8.1、温度界（8.3）、平稳策略的归一化正则成本、差额（8.4）、一状态例，以及练习 8.1 至 8.5 和五份配对题解。 [正文](../../../books/stochastic-control/08_relative_entropy_regularized_bellman.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第八章) · [来源锚](../../source-anchors/book-stochastic-control/08-entropy-regularized-bellman.md)

逐项严格对数界复用 Mathlib。结合有限概率归一化，得到相对熵非负且仅在两分布相同时为零，涵盖动作分布的零质量项。对数展开得到 Gibbs 变分恒等式和唯一取小规则。将真实阶段成本和折扣后的转移期望代入候选向量，得到正则 Bellman 更新的对数配分式和逐状态取小分布。 [EntropyRegularizedBellman.lean](EntropyRegularizedBellman.lean)

任意动作分布保留同一相对熵代价，比较两次 Bellman 更新便得到折扣收缩和唯一不动点。以真实有限历史路径律求每轮条件成本和正则代价的期望，借助有限基准最小正权证明折扣级数收敛。有限期末项抵消后的值给出全部历史策略的成本下界，Gibbs 平稳策略从每个起点取等。比较软、硬一步更新并取有限状态上的最大有符号差，得到线性的值函数温度界及正侧的零温极限。 [EntropyRegularizedControl.lean](EntropyRegularizedControl.lean)

平稳归一化成本使用实际折扣占用加权动作成本与状态相对熵，等于从给定先验出发的真实正则折扣期望乘以 $1-\beta$。将流平衡差额按被核验策略的状态占用整理，得到其动作分布相对 Gibbs 规则的加权相对熵。正占用的状态达到最优恰在动作分布一致时，先验全支撑时逐状态一致。 [EntropyRegularizedOccupation.lean](EntropyRegularizedOccupation.lean)

在均匀基准的一状态两动作例中，以共同的折扣延续因子化简配分函数，得到真实不动点和高成本动作概率。该概率在温度从正侧趋零时趋零。正则最优值严格为正，硬最优值为零。始终选择免费动作仍有正的相对熵费用。 [EntropyRegularizedExamples.lean](EntropyRegularizedExamples.lean)

对非均匀基准的一状态问题，验证两项最优权重、真实正则价值以及 $v_\tau/\tau$ 的零温正侧极限。高温时用 Mathlib 的指数二次余差和对数夹逼核对概率、价值以及基准策略的实际折扣账。确定只选免费动作时，用式（8.4）和两项归一化成本直接相减得到同一非负差额。 [EntropyTemperatureExercises.lean](EntropyTemperatureExercises.lean)

零基准权重的反例采用扩展非负代价。沿支持路径首次给免费动作正概率的规则付出无穷折扣成本，沿该路径始终选成本一的动作才有有限成本，其正则最优值为 $1/(1-\beta)$。三态模型核对初始两动作的硬并列，通过实际正则不动点证明从正温侧趋零时，到 $B$ 的 Gibbs 概率趋于 $1/3$，而除以温度的延续成本差趋于 $\log 2$。 [EntropySupportExercises.lean](EntropySupportExercises.lean)

## 复核

在 `formalization/` 中使用 Lean `4.29.1` 与清单固定的 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`，只构建本批模块并重放来源和传递公理检查。

```sh
lake build MathLibrary/StochasticControl/FiniteHorizon.lean \
  MathLibrary/StochasticControl/Maintenance.lean MathLibrary/StochasticControl/Information.lean \
  MathLibrary/StochasticControl/CountableActions.lean
lake --wfail build MathLibrary/StochasticControl/DiscountedGreedyExample.lean
lake --wfail build MathLibrary/StochasticControl/PoissonExamples.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/MarkovAverageExamples.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/FairChainVariance.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/RelativeValueExamples.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/FiniteAverageNumerical.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/BeliefObservationValue.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/BeliefGridExamples.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/DiscountedOccupationExamples.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/DiscountedOccupationSupport.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/EntropyRegularizedBellman.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/EntropyRegularizedControl.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/EntropyRegularizedExamples.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/EntropyTemperatureExercises.lean
lake --no-cache --wfail build MathLibrary/StochasticControl/EntropySupportExercises.lean
python3 verify_sources.py --index MathLibrary/StochasticControl/SOURCE_INDEX.jsonl
```

## 第九章　多闭类平均成本与向量 Poisson 方程

核对定理 9.1、9.2、例 9.3、练习 9.1 至 9.5 及五份配对题解。正文另索引闭类分解和统一进入尾界、吸收投影定义与周期反例。 [正文](../../../books/stochastic-control/09_multichain_gain_and_poisson_equation.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第九章) · [来源锚](../../source-anchors/book-stochastic-control/09-multichain-gain.md)

对每个起点，从可达集势最小的可达状态构造闭不可约类。按闭类首次进入概率混合各类平稳均值，得到固定所有调和向量的投影。有限维算子 $I-P+\Pi$ 给出唯一归一化偏差。实际路径的期望账与转移幂账一致，由有界端点修正得到所有起点的平均成本极限。 [ClosedCommunicatingClasses.lean](ClosedCommunicatingClasses.lean) · [MultichainAbsorption.lean](MultichainAbsorption.lean) · [MultichainPoisson.lean](MultichainPoisson.lean) · [MultichainPath.lean](MultichainPath.lean)

实际首次进入时刻的尾和给出统一期望界。三态模型核对每步留存及两处吸收概率、路径期望账及精确等待均值。确定性交替模型使用本章成本 $1,3$，核对两态归一化偏差及奇偶余账。 [MultichainHittingTime.lean](MultichainHittingTime.lean) · [MultichainExamples.lean](MultichainExamples.lean) · [MultichainPeriodic.lean](MultichainPeriodic.lean)

## 第十章　Blackwell 最优性与折扣展开

核对定理 10.1、推论 10.2、练习 10.1 至 10.5 及五份配对题解。正文另索引固定策略的有理式、折扣展开与比较、Abel–Cesàro 比较及平均最优不能推出 Blackwell 最优的反例。 [正文](../../../books/stochastic-control/10_blackwell_optimality_in_finite_control.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第十章) · [来源锚](../../source-anchors/book-stochastic-control/10-blackwell-optimality.md)

有限策略表的实际无限折扣值由非奇异矩阵求解。Cramer 法则和多项式介值定理给出共同折扣阈值，再复用第二章的 Bellman 最优性涵盖任意历史策略。向量 Poisson 方程给出折扣展开，第二个 Poisson 解给出一致余项界。 [BlackwellRational.lean](BlackwellRational.lean) · [BlackwellOptimality.lean](BlackwellOptimality.lean) · [MultichainDiscount.lean](MultichainDiscount.lean)

有界序列的绝对可和 Cauchy 乘积给出 Abel–Cesàro 恒等式、权重前缀消失和上下极限比较。把阶段成本序列对齐实际状态动作联合律后，Blackwell 表在所有起点达到最优期望上平均。 [AbelCesaro.lean](AbelCesaro.lean) · [BlackwellAverage.lean](BlackwellAverage.lean)

原三态和交替模型的折扣值均由实际核逐态核对。初始付款模型验证相同增益偏差仍可有严格折扣差、永久流量的切换值及平均最优的反例。一状态模型采用题解的双指数块长，在实际非平稳策略上验证上下平均分别为零、一，以及全零策略的双重最优性。 [BlackwellDiscountExamples.lean](BlackwellDiscountExamples.lean) · [BlackwellOpeningExamples.lean](BlackwellOpeningExamples.lean) · [BlackwellOscillatingAverage.lean](BlackwellOscillatingAverage.lean)

## 第十一章　有限期指数风险

核对指数确定等价的定义及界、例 11.1、定理 11.2、命题 11.3 和 11.4，以及习题 11.1 至 11.5 与配对题解。 [正文](../../../books/stochastic-control/11_finite_horizon_exponential_risk.md) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第十一章) · [来源锚](../../source-anchors/book-stochastic-control/11-exponential-risk.md)

有限分布的正指数矩定义确定等价。核对常数、平移、期望下界及严格性，并把上界限于正概率支持。两个指定 Bernoulli 例子核对期望、指数矩和实际排序。 [ExponentialCertaintyEquivalent.lean](ExponentialCertaintyEquivalent.lean) · [ExponentialRiskExamples.lean](ExponentialRiskExamples.lean)

用原有政策树的真实路径期望建立乘法倒推。每阶段取最小的确定性 Markov 表达到所有起点的下界，原成本尺度给出终端值与逐态最小 Bellman 式。 [ExponentialRiskBellman.lean](ExponentialRiskBellman.lean)

把参考转移律限制到正概率支持，在该子类型复用相对熵和 Gibbs 最优性，再把唯一最优律延拓至全状态。两点习题逐项核对倾斜后的质量、相对熵及其化简和变分最大值。 [ExponentialRiskEntropy.lean](ExponentialRiskEntropy.lean) · [ExponentialRiskEntropyExamples.lean](ExponentialRiskEntropyExamples.lean)

任意概率空间上的有界实成本具有统一的二阶余项。用实际历史树的路径概率比较期望和风险最优值，共享误差界涵盖所有起点和时刻。大风险极限按正转移支持倒推，每个剩余阶段的误差至多为一次对数概率代价。原两点成本的闭式、一阶修正和大参数极限也逐项核对。 [ExponentialRiskSmallParameter.lean](ExponentialRiskSmallParameter.lean) · [ExponentialRiskSmallValue.lean](ExponentialRiskSmallValue.lean) · [ExponentialRiskWorstCase.lean](ExponentialRiskWorstCase.lean)

逐阶段可变的确定收费使最优值平移相应的后缀总费用，包含并列在内的最小动作集合保持一致。两轮预防模型核对两种价值的全部候选和原题指定的相反最优选择。 [ExponentialRiskCostShift.lean](ExponentialRiskCostShift.lean) · [ExponentialRiskPrevention.lean](ExponentialRiskPrevention.lean)

## 第十二章　长期风险与正转移 Bellman 算子

定常对数 Bellman 算子采用一阶段真实风险价值。沿插值线的导数等于倾斜行下的增量期望。全正转移的全模型极值给出公共质量比例，逐动作取最小后得到引理 12.1 的严格跨度收缩。 [正文](../../../books/stochastic-control/12_risk_sensitive_average_and_positive_bellman.md) · [来源锚](../../source-anchors/book-stochastic-control/12-positive-risk-bellman.md) · [RiskSensitiveSpan.lean](RiskSensitiveSpan.lean)

定理 12.2 给出唯一归一化偏差和唯一增长率。偏差随 Bellman 迭代几何收敛，定常最小动作表的真实路径风险达到最优增长率，任意历史策略的下极限受同一最优值约束。 [RiskSensitiveGrowth.lean](RiskSensitiveGrowth.lean) · [RiskSensitivePolicyGrowth.lean](RiskSensitivePolicyGrowth.lean)

例 12.3 和习题 12.1、12.2 及两份题解均采用原转移行与成本。吸收模型逐态核对迭代和增长率，相同转移行的模型给出精确本征对、残差两端与实际零跨度。 [RiskSensitiveTwoState.lean](RiskSensitiveTwoState.lean) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第十二章)

定理 12.4 用残差端点限制最优增长率、偏差跨度和真实贪心策略的增长差。习题 12.3 和 12.5 分别核对平移与零宽区间、原数值证书及归一化后的逐坐标绝对界。 [RiskSensitiveResidual.lean](RiskSensitiveResidual.lean) · [RiskSensitiveResidualExercises.lean](RiskSensitiveResidualExercises.lean)

固定动作表的费用加权矩阵经对角相似变换后有共同正行和。实际无穷算子范数与常向量给出复谱半径，原定常策略的每步风险增长率与对数谱半径公式一致。 [RiskSensitiveSpectralRadius.lean](RiskSensitiveSpectralRadius.lean)

习题 12.4 核对原甲乙动作的转移与费用、两个指数风险候选值及严格排序。实际定常策略的风险评价唯一选择乙，两个固定动作在普通平均成本下均为一。至此，第十二章的编号正文对象与五题及其配答均已核对。 [RiskSensitiveActionChoice.lean](RiskSensitiveActionChoice.lean)

## 第十三章　正转移滤波与记忆衰减

用原转移概率与读数似然构造联合核，核对预测、一步严格正后验及原归一化公式。Hilbert 距离是逐坐标对数比例的跨度。同读数下，真实后验的距离等于两个预测之间的距离。 [正文](../../../books/stochastic-control/13_positive_belief_filter_and_memory_loss.md) · [来源锚](../../source-anchors/book-stochastic-control/13-positive-belief-filter.md) · [PositiveBeliefDistance.lean](PositiveBeliefDistance.lean)

引理 13.1 对实际预测列作对数插值，用同一公共质量比例比较倾斜导数。预测及共同观测更新的距离均至多为原距离的 $1-\varepsilon/M$ 倍。 [PositiveBeliefContraction.lean](PositiveBeliefContraction.lean)

定理 13.2 允许初始表含零坐标。首步使后验严格正并提供共同距离界，其余步按原收缩因子缩小误差；概率公共质量公式给出总变差界。练习 13.4 核对原转移矩阵，证明窗口上界恰从五步开始通过阈值。 [PositiveBeliefWindow.lean](PositiveBeliefWindow.lean) · [PositiveBeliefWindowExample.lean](PositiveBeliefWindowExample.lean) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第十三章)

练习 13.1 至 13.3 核对原数值后验、相反读数造成的距离和单位转移下保持不变的真实滤波过程。练习 13.5 直接复用第五章的后验平均等式。 [PositiveBeliefFilterExamples.lean](PositiveBeliefFilterExamples.lean) · [BeliefKernel.lean](BeliefKernel.lean)

## 第十四章　后验收缩与长期平均成本

原后验核在 Hilbert 度量下紧致，其与概率单纯形中的闭核同胚。有限最小似然和全动作的最大行间总变差均取到，原混合系数控制实际预测律和读数律的总变差。 [BeliefCoreCompact.lean](BeliefCoreCompact.lean)

引理 14.1 构造真实有限读数律的耦合，核对观测不同时的概率恰为总变差。后验进入具有统一坐标下界的集合，同读数由第十三章的收缩界控制，其他情形使用集合的 Hilbert 直径，因此得到原条件期望算子的 Lipschitz 界。 [正文](../../../books/stochastic-control/14_belief_average_cost_under_contraction.md) · [来源锚](../../source-anchors/book-stochastic-control/14-belief-average-cost.md) · [BeliefObservationCoupling.lean](BeliefObservationCoupling.lean) · [BeliefStepLipschitz.lean](BeliefStepLipschitz.lean)

定理 14.2 在紧 Hilbert 核上以折扣固定点的相对值取得原平均成本方程和统一的 Lipschitz 界。偏差连续延拓至整个概率单纯形，固定可测选择达到共同的期望平均成本，任意历史策略的下极限受该共同值所限。首步任选动作后再使用固定规则，仍得到相同极限。 [BeliefVanishingDiscount.lean](BeliefVanishingDiscount.lean) · [BeliefAverageOptimality.lean](BeliefAverageOptimality.lean)

推论 14.3 用实际已发生的动作读数对更新有限窗口，从任意启动表重放该窗口后选择动作。原论证的两次动作值比较和共同记录距离界控制每步残差。窗口未满时可任选动作，有限起步误差不影响长期期望平均上界。 [BeliefWindowAverage.lean](BeliefWindowAverage.lean)

练习 14.1 至 14.3 核对原两态观测模型的严格收缩证书、同行转移模型中末尾动作读数对对实际后验的确定性，以及区分两个直径后的两步窗口数值界。 [BeliefAverageExamples.lean](BeliefAverageExamples.lean) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第十四章)

练习 14.4 将每步误差沿真实历史策略的期望成本望远镜求和，得到有限期误差及长期上下极限。练习 14.5 核对单位转移下不变的后验、依赖先验的实际平均成本和共同平均方程无解。 [BeliefAverageResidual.lean](BeliefAverageResidual.lean) · [BeliefAverageNoMixing.lean](BeliefAverageNoMixing.lean)

## 第十五章　有限状态生成元的折扣统一化

有限状态的合法动作集可随状态变化。原非对角速率确定退出率、生成元对角项和统一化的有限概率行。共同速率与条件期望增量相乘得到生成元作用。原折扣 Bellman 算子收缩，迭代趋于唯一固定点；同一个解也由原生成元最小方程刻画。 [正文](../../../books/stochastic-control/15_finite_ctmdp_discounted_uniformization.md) · [来源锚](../../source-anchors/book-stochastic-control/15-continuous-time-uniformization.md) · [ContinuousTimeUniformization.lean](ContinuousTimeUniformization.lean)

对实际指数等待时间计算折扣因子期望和等待段的折现成本，核对原生存权重积分。练习 15.3 核对三张概率行、折扣 $3/4$、慢动作成本 $1/4$ 与快动作成本 $1/3$，以及慢动作钟响时进入状态零的概率 $1/3$。 [ContinuousTimeClockDiscount.lean](ContinuousTimeClockDiscount.lean) · [ContinuousTimeClockExample.lean](ContinuousTimeClockExample.lean) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第十五章)

原生成元残差范数除以折现率给出 Bellman 值的最大范数误差上界。练习 15.1 的原两态方程给出值表 $(1/2,3/4)$；练习 15.4 的常值试算表得到残差 $(−1/2,1/2)$、证书 $1/2$ 和精确表误差 $1/4$。 [ContinuousTimeGeneratorResidual.lean](ContinuousTimeGeneratorResidual.lean) · [ContinuousTimeResidualExample.lean](ContinuousTimeResidualExample.lean) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第十五章)

实际路径的期望折现积分及其策略下确界都满足 $C/\rho$ 的统一绝对值界。练习 15.5 在每个策略的概率测度下计算共同成本平移 $k/\rho$，得到最优值的相同改变量，且每个最优策略保持最优。 [ContinuousTimeCostShift.lean](ContinuousTimeCostShift.lean) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第十五章)

## 第十六章　单位时间平均成本与归一偏差

对统一化的实际合法转移行逐列取最小值，列和给出最大公用概率质量，正列和时可取到。原零折现算子精确复用第四章的离散跨度收缩定理。把每环收益乘时钟速率得到原单位时间生成元最小方程，参考态归一解唯一；更换参考态只平移偏差的公共常数。 [正文](../../../books/stochastic-control/16_finite_ctmdp_average_bias_and_abel_limit.md) · [来源锚](../../source-anchors/book-stochastic-control/16-continuous-time-average-bias.md) · [ContinuousTimeAverageBias.lean](ContinuousTimeAverageBias.lean) · [SpanBellman.lean](SpanBellman.lean)

试算表由单位时间收益除以折现率再加上偏差组成，其生成元残差给出原两条均匀误差界与收益极限。真实折扣算子的时钟缩放产生归一偏差方程，共同概率收缩给出原跨度误差界与同参考态的最大范数收敛。 [ContinuousTimeAbelLimit.lean](ContinuousTimeAbelLimit.lean)

练习 16.1 求得原单动作模型的单位时间平均收益 $2/3$ 和归一状态一偏差 $1/3$，并核对不变分布的平衡流。练习 16.4 验证任意正折现率的显式唯一解，得到原收益与相对偏差极限，以及状态零在减去 $g/\rho$ 后的非零极限 $-2/9$。 [ContinuousTimeTwoStateLimits.lean](ContinuousTimeTwoStateLimits.lean) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第十六章)

练习 16.2 核对快动作的平均收益 $8/15$、归一偏差 $4/15$ 和实际动作值比较。练习 16.3 核对保留快动作或只留慢动作时的最大公共质量 $1/3$ 与 $1$，以及原跨度收缩界。练习 16.5 则计算两个吸收起点各自的时间平均与折现极限，并验证公共质量为零和共同收益方程无解。 [ContinuousTimeRepairAverage.lean](ContinuousTimeRepairAverage.lean) · [ContinuousTimeAbsorbingExample.lean](ContinuousTimeAbsorbingExample.lean) · [题解](../../../books/stochastic-control/SOLUTIONS.md#第十六章)

## 第十七章　未归一风险信息状态

有限隐藏路径与可见历史的真实联合概率律允许核和成本随时间变化。风险状态的每个分量是过去指数成本乘实际状态与历史事件的期望，空历史处等于原先验。命题 17.1 核对确定性动作分支的源矩阵更新，并将各实际终端历史的贡献汇总成完整指数期望。 [正文](../../../books/stochastic-control/17_partial_observation_and_risk_weighted_information_states.md) · [来源锚](../../source-anchors/book-stochastic-control/17-risk-belief-history.md) · [RiskBeliefHistory.lean](RiskBeliefHistory.lean)
