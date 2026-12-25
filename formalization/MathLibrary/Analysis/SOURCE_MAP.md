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
| 23 一维闭集 Whitney 延拓 | 0 | 9 | 0 | 0 |
| 合计 | 70 | 221 | 0 | 0 |

前 12 章已有索引中的 180 项和第 13 章的 15 个编号对象与习题均完整匹配。第 14 至 21 章的索引覆盖多重积分、换元、反常积分、幂级数、Abel 端点以及 Stieltjes 积分和 Helly 选择。累计 291 项中有 291 项完整匹配。114 份配对题解中有 114 份结论通过核验。验收粒度为索引中的数学对象和配对题解，整章级验收数为 0。

## 后续章节的核验范围

- 第 14 章已核验闭矩形上下和、逐点截线 Darboux 积分的两个次序，以及连续权函数零延拓的 Jordan–Riemann 解释。五道习题已核验，包括同一抛物线带的竖、横两种精确闭截面和两项逐次积分。
- 第 15 章已核验三角换元、极坐标换元和扇形面积公式、三角剪切例及五道习题。反向三角参数的像域与有号 Jacobian、闭四分之一圆的两种积分方法均已核验。扇形面积式的第一象限竖切推导另计。
- 第 16 章已核验小方格的统一误差模量、Jordan 面积双侧界、连续权函数换元及五道习题。复平方的精确两重覆盖、固定和变换的单射与实算积分均有实际 Riemann 证据。
- 第 17 章已核验反常积分及一致参数极限。第 18、19 章保留实幂级数、逐项微积分与 Abel 端点的逐项验收记录。
- 第 20 章已核验严格递增闭端点划分给出的总变差、规范 Jordan 分解、Stieltjes 标记和、存在性、两类公式、线性、正性、跳跃和点值改动，以及五道习题。光滑和带跳跃的多项式习题均实算两条积分路径。
- 第 21 章已核验 Helly 逐点选择及选取子列的变差下极限、Helly–Bray 积分收敛、移动跳跃例，以及练习 21.1、21.2、21.4、21.5。还核验了任意有限非负权重的同子列紧性，两端点的原子权重都计入。
- 第 22 章已核验平坦基函数、显式截断、一维 Borel 定理及带参数版本。联合光滑、各参数的真实逐阶导数、公共横向支撑和紧参数集上的混合导数一致可和均有对应。已核验练习 22.1、22.2、22.3、22.4、22.5 与配对解答。
- 第 23 章已核验 Whitney 余项的统一条件、可数开空隙分解、Hermite 两端数据与实际导数界，以及完整的非空紧集一维 C¹ 延拓。在闭集积点用小空隙余项和长空隙端点估计求出真实导数。已核验练习 23.1、23.2、23.3、23.4、23.5 与配对解答。

## 来源身份

逐条记录保留原对象标题、原文路径、闭行区间及数学语义。已有登记 ID 继续使用，习题及解答保留原有 `data-mb` 标识。普通编号和单独公式通过固定修订的源码位置定位。`file_sha256` 来自该 Git 修订的整文件原始字节，`sha256` 来自保留行尾的原文或配对题解片段。基线登记器的题解整文件 SHA 早于实际基线 Git 内容，涉及题解用实际字节重新计算并核对原有配对。

Math Workspace `prepare`、`lean verify` 与 `lean coverage` 在固定来源的隔离副本中执行。原生 `h-*` 对象识别数为 0。

## 教材引文核对

- 命题 7.4 的加权平均证明应引用命题 6.2 的 Darboux 积分保序性。 [原文](../../../books/mathematical-analysis/07_taylor_formula_and_remainders.md)
- 定理 9.7 的证明末段用到同区间 Darboux 可积函数的线性和保序。保序见命题 6.2，相关误差也可直接用同一分割的上下和夹逼。 [原文](../../../books/mathematical-analysis/09_uniform_convergence_of_functions.md)

## 复验

累计 88 个分析模块通过 Lake 构建，本轮新增的 114 个公开声明和 76 个私有具名声明通过严格签名与公理检查。合并索引重放覆盖 291 条源记录与 1288 个去重声明。公理依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。固定基线的严谨性与教材叙事脚本均通过严格检查。

在 `formalization` 内可运行模块目标和对应索引验证。

```sh
lake build MathLibrary.Analysis.BorelCutoffScaling MathLibrary.Analysis.BorelJetParity MathLibrary.Analysis.WhitneyGapGeometry MathLibrary.Analysis.SmoothFlatNonanalyticExample MathLibrary.Analysis.SmoothJetNoContinuousSection MathLibrary.Analysis.WhitneyHermiteGap MathLibrary.Analysis.ParametricBorelSmoothJets MathLibrary.Analysis.WhitneyCompatibility MathLibrary.Analysis.WhitneyReciprocalExamples MathLibrary.Analysis.WhitneyHermiteEndpointStability MathLibrary.Analysis.WhitneyExtension MathLibrary.Analysis.ParametricBorelJetExample MathLibrary.Analysis.WhitneyFiniteCompatibility MathLibrary.Analysis.WhitneyCantorStaircase
python3 verify_sources.py --index MathLibrary/Analysis/SOURCE_INDEX.jsonl
```
