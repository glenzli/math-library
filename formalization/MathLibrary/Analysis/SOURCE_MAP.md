# 数学分析 Lean 核对

来源为 Git 修订 `3d168f1f9c5c91646fef8acdae71728fced63090` 的《数学分析》。工程固定使用 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。 [逐对象索引](SOURCE_INDEX.jsonl)

| 章节 | 完整复用 Mathlib | 完整匹配且用到本库证明 | 部分匹配 | 待完成 |
| --- | ---: | ---: | ---: | ---: |
| 1 实数的完备性与数列极限 | 8 | 8 | 0 | 0 |
| 2 Cauchy 判据与收敛子列 | 7 | 6 | 0 | 0 |
| 3 连续性与一致连续 | 8 | 7 | 0 | 0 |
| 4 导数与中值定理 | 11 | 6 | 0 | 0 |
| 5 Riemann 积分与上下和 | 0 | 15 | 0 | 0 |
| 6 微积分基本定理 | 0 | 17 | 0 | 0 |
| 7 Taylor 公式与误差估计 | 2 | 12 | 0 | 0 |
| 8 数项级数与绝对收敛 | 8 | 10 | 0 | 0 |
| 9 函数列与一致收敛 | 6 | 10 | 0 | 0 |
| 10 多元函数的可微性 | 8 | 8 | 0 | 0 |
| 11 隐函数与正则等值集 | 1 | 10 | 0 | 0 |
| 12 逆函数定理 | 1 | 11 | 0 | 0 |
| 13 单积分换元 | 0 | 15 | 0 | 0 |
| 14 多重积分与 Jordan 区域 | 0 | 9 | 0 | 0 |
| 15 三角结构换元与极坐标积分 | 0 | 9 | 0 | 0 |
| 16 平面 Jordan 区域的换元 | 0 | 9 | 0 | 0 |
| 17 反常积分与一致参数极限 | 0 | 10 | 0 | 0 |
| 18 实幂级数与内点微积分 | 7 | 3 | 0 | 0 |
| 19 部分求和与 Abel 端点 | 2 | 10 | 0 | 0 |
| 20 Riemann–Stieltjes 和与分部积分 | 0 | 11 | 0 | 0 |
| 21 Helly 选择与 Stieltjes 积分收敛 | 0 | 8 | 0 | 0 |
| 22 Borel 光滑导数实现与平坦截断 | 1 | 8 | 0 | 0 |
| 23 一维闭集 Whitney 延拓 | 0 | 10 | 0 | 0 |
| 24 Rademacher 可微性与方向一致性 | 2 | 7 | 0 | 0 |
| 25 高维 Whitney 立方体与大紧集 | 0 | 12 | 0 | 0 |
| 26 McShane–Whitney 极值 Lipschitz 延拓 | 1 | 7 | 0 | 0 |
| 合计 | 73 | 248 | 0 | 0 |

前 12 章已有索引中的 180 项和第 13 章的 15 个编号对象与习题均完整匹配。第 14 至 21 章的索引覆盖多重积分、换元、反常积分、幂级数、Abel 端点以及 Stieltjes 积分和 Helly 选择。截至第 26 章的索引有 321 项完整匹配，129 份配对题解的结论通过核验。验收粒度为索引中的数学对象和配对题解，整章级验收数为 0。

## 后续章节的核验范围

- 第 14 章已核验闭矩形上下和、逐点截线 Darboux 积分的两个次序，以及连续权函数零延拓的 Jordan–Riemann 解释。五道习题已核验，包括同一抛物线带的竖、横两种精确闭截面和两项逐次积分。
- 第 15 章已核验三角换元、极坐标换元和扇形面积公式、三角剪切例及五道习题。反向三角参数的像域与有号 Jacobian、闭四分之一圆的两种积分方法均已核验。扇形面积式的第一象限竖切推导另计。
- 第 16 章已核验小方格的统一误差模量、Jordan 面积双侧界、连续权函数换元及五道习题。复平方的精确两重覆盖、固定和变换的单射与实算积分均有实际 Riemann 证据。
- 第 17 章已核验反常积分及一致参数极限。第 18、19 章保留实幂级数、逐项微积分与 Abel 端点的逐项验收记录。
- 第 20 章已核验严格递增闭端点划分给出的总变差、规范 Jordan 分解、Stieltjes 标记和、存在性、两类公式、线性、正性、跳跃和点值改动，以及五道习题。光滑和带跳跃的多项式习题均实算两条积分路径。
- 第 21 章已核验 Helly 逐点选择及选取子列的变差下极限、Helly–Bray 积分收敛、移动跳跃例，以及练习 21.1、21.2、21.4、21.5。还核验了任意有限非负权重的同子列紧性，两端点的原子权重都计入。
- 第 22 章已核验平坦基函数、显式截断、一维 Borel 定理及带参数版本。联合光滑、各参数的真实逐阶导数、公共横向支撑和紧参数集上的混合导数一致可和均有对应。已核验练习 22.1、22.2、22.3、22.4、22.5 与配对解答。
- 第 23 章已核验 Whitney 余项的统一条件、可数开空隙分解、Hermite 两端数据与实际导数界，以及完整的非空紧集一维 C¹ 延拓。在闭集积点用小空隙余项和长空隙端点估计求出真实导数。构造对固定紧集上的数据线性，并满足教材给出的函数值与导数一致范数界。已核验练习 23.1、23.2、23.3、23.4、23.5 与配对解答。
- 第 24 章已核验真实线导数的可测性、存在性、线性相容与弱积分恒等式，以及有限维开集上局部 Lipschitz 映射的 Rademacher 定理。相应标量弱导数以实际 Fréchet 导数表示。全方向可导却不全微分的连续函数反例与有限方向网升级也有精确核验。已核验练习 24.1、24.2、24.3、24.4、24.5 与配对解答。
- 第 25 章已核验紧集上的高维 Whitney 一阶延拓。用真实最大二进制块、固定坐标乘积截断和最近点切平面，验证了局部有限拼接、外部光滑性、全局 C¹ 和原指定值与梯度。已核验 Lipschitz 函数在任意小测度损失的大紧集上同时保留值与梯度的推论。原 dyadic 延拓的 Hölder 速率与练习 25.1、25.2、25.3、25.4、25.5 的配对解答均通过核验。
- 第 26 章已核验真实上下包络的极值、全区间可达及稳定性。任意指标集上 ℓ∞ 的延拓直接对应 Mathlib。练习 26.1、26.2、26.3、26.4、26.5 已与配答核对，包含裁剪、同常数 Hölder 延拓和逐坐标欧氏上包络的尖锐常数。

## 第 27 至 29 章的对象核对

| 范围 | 完整对应对象 | 配对题解 | 其中本次新证对象 |
| --- | ---: | ---: | ---: |
| 第 27 章 Hilbert 延拓、反例与练习 | 9 | 5 | 0 |
| 第 28 章细网格极限、练习 28.1 和 28.5 | 3 | 2 | 3 |
| 第 29 章有限穿越积分式和练习 29.3 | 2 | 1 | 2 |

第 27 章的有限球交、实复 Hilbert 延拓、闭凸值域、四面体反例及五道练习复用 `cfa32e0` 已有 Lean 证明。这九项是本轮新增的语义对应记录。第 28 章的细网格极限包含无穷长度，雪花度量练习包含无可积控制和双侧差商发散，最大范数抛物线练习给出精确速度、长度及与欧氏弧长的严格比较。度量导数、一般弧长重参数和 Banach 层数主公式仍有未覆盖分项。

索引现有 335 个完整对象，其中 73 个直接复用 Mathlib，262 个含本库声明。137 份配对题解的结论已核对。表中的对象来自固定版原书，新增锚点通过 [Math Workspace 来源投影](SourceAnchors/) 保存。投影把原断言及对应证明、题解接入正式标记，保留原文件、行区间及原始字节哈希的对应。投影中的引用按所指原对象改用稳定标识。题目与题解的 `data-mb` 标识保留在来源索引。 [本轮 14 项契约](SourceAnchors/lean-contracts.json)

Lean 4.29.1 与固定 Mathlib 上，本轮 11 个变更模块通过严格检查。专项索引重放核验了 14 个原文区间、8 个配答区间和 53 个不同的 Lean 声明。公理仅为 `propext`、`Classical.choice`、`Quot.sound`。Math Workspace 验证和捕获了这 14 个已复核的锚点。依赖重放确认了有限球交到延拓、延拓到闭凸值域及投影习题的直接对应。饱和线段题在 Lean 中直接构造达到值，三角形题通过 `triangle_mean_sq_dist` 间接使用平方重心恒等式。

可从 `formalization/` 运行以下模块目标及来源索引重放。在配置了 `MathLibrary/Analysis` 源根的隔离 Math Workspace 中使用 `SourceAnchors` 的 Markdown 页与契约复查锚点。公共入口的导入由共享工程维护者集成。

```sh
lake build MathLibrary.Analysis.KirszbraunExtension MathLibrary.Analysis.KirszbraunSaturatedSegment MathLibrary.Analysis.SupNormTriangleExtension MathLibrary.Analysis.TetrahedronLipschitzCounterexample MathLibrary.Analysis.MetricCurveSampling MathLibrary.Analysis.SupNormParabolaLength MathLibrary.Analysis.SnowflakeCurveLength MathLibrary.Analysis.CrossingCountIntegrals
python3 verify_sources.py --index MathLibrary/Analysis/SOURCE_INDEX.jsonl
```

## 来源身份

逐条记录保留原对象标题、原文路径、闭行区间及数学语义。已有登记 ID 继续使用，习题及解答保留原有 `data-mb` 标识。普通编号和单独公式通过固定修订的源码位置定位。`file_sha256` 来自该 Git 修订的整文件原始字节，`sha256` 来自保留行尾的原文或配对题解片段。基线登记器的题解整文件 SHA 早于实际基线 Git 内容，涉及题解用实际字节重新计算并核对原有配对。

Math Workspace `prepare`、`lean verify` 与 `lean coverage` 在固定来源的隔离副本中执行。原生 `h-*` 对象识别数为 0。

## 教材引文核对

- 命题 7.4 的加权平均证明应引用命题 6.2 的 Darboux 积分保序性。 [原文](../../../books/mathematical-analysis/07_taylor_formula_and_remainders.md)
- 定理 9.7 的证明末段用到同区间 Darboux 可积函数的线性和保序。保序见命题 6.2，相关误差也可直接用同一分割的上下和夹逼。 [原文](../../../books/mathematical-analysis/09_uniform_convergence_of_functions.md)

## 复验

累计 107 个分析模块通过 Lake 构建，本轮新增的 40 个公开声明和 19 个私有具名声明通过严格签名与公理检查。合并索引重放覆盖 321 条源记录与 1639 个去重声明。公理依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。固定基线的严谨性与教材叙事脚本均通过严格检查。

在 `formalization` 内可运行模块目标和对应索引验证。

```sh
lake build MathLibrary.Analysis.WhitneyExteriorGluing MathLibrary.Analysis.McShaneWhitneyExtensions MathLibrary.Analysis.EuclideanUpperEnvelopeExample MathLibrary.Analysis.WhitneyHolderRates MathLibrary.Analysis.McShaneWhitneyExamples
python3 verify_sources.py --index MathLibrary/Analysis/SOURCE_INDEX.jsonl
```
