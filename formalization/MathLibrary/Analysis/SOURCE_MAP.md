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
| 14 多重积分与 Jordan 区域 | 0 | 2 | 0 | 0 |
| 16 平面 Jordan 区域的换元 | 0 | 7 | 0 | 2 |
| 17 反常积分与一致参数极限 | 0 | 10 | 0 | 0 |
| 18 实幂级数与内点微积分 | 7 | 3 | 0 | 0 |
| 19 部分求和与 Abel 端点 | 2 | 10 | 0 | 0 |
| 合计 | 69 | 167 | 0 | 2 |

前 12 章已有索引中的 180 项、第 13 章的 15 个编号对象与习题，以及第 17、18、19 章各自的 10、10、12 个索引对象均完整匹配。累计 238 项中有 236 项完整匹配。85 份配对题解中有 83 份结论通过核验。验收粒度为索引中的数学对象和配对题解，整章级验收数为 0。

## 后续章节的核验范围

- 第 14 章已核验定义 14.2 和命题 14.3，包括连续权函数零延拓的矩形 Riemann 可积性、外包矩形独立性与有界边界改值。第 16 章已核验小方格误差模量的统一构造、Jordan 面积双侧界和连续权函数的 Riemann 换元。非线性网格例及习题 16.1–16.3 已逐题核验，习题 16.4、16.5 待完成。
- 第 17 章已核验实际 Darboux 尾段 Cauchy 判据、一致参数极限和反常积分号下求导。习题 17.1 的条件收敛、习题 17.4 的指数 Frullani 积分、习题 17.5 的阻尼余弦积分及正文阻尼正弦积分都逐一核验了所需端点与尾界。
- 第 18 章核验了三个同半径级数的逐端点行为、任意阶导数级数在内闭区间的一致收敛、Darboux 逐项积分和系数公式，另有七项完整复用 Mathlib。第 19 章核验了含端点的一致 Abel 定理、一致 Dirichlet 判据、部分和变换、三角级数的局部一致收敛、余弦级数的对数边界值及本章习题。

## 来源身份

逐条记录保留原对象标题、原文路径、闭行区间及数学语义。已有登记 ID 继续使用，习题及解答保留原有 `data-mb` 标识。普通编号和单独公式通过固定修订的源码位置定位。`file_sha256` 来自该 Git 修订的整文件原始字节，`sha256` 来自保留行尾的原文或配对题解片段。基线登记器的题解整文件 SHA 早于实际基线 Git 内容，涉及题解用实际字节重新计算并核对原有配对。

Math Workspace `prepare`、`lean verify` 与 `lean coverage` 在固定来源的隔离副本中执行。原生 `h-*` 对象识别数为 0。

## 教材引文核对

- 命题 7.4 的加权平均证明应引用命题 6.2 的 Darboux 积分保序性。 [原文](../../../books/mathematical-analysis/07_taylor_formula_and_remainders.md)
- 定理 9.7 的证明末段用到同区间 Darboux 可积函数的线性和保序。保序见命题 6.2，相关误差也可直接用同一分割的上下和夹逼。 [原文](../../../books/mathematical-analysis/09_uniform_convergence_of_functions.md)

## 复验

累计 49 个分析模块通过 Lake 构建，本轮新增的 41 个公开声明和 66 个私有具名声明通过严格签名与公理检查。合并索引重放覆盖 238 条源记录与 810 个去重声明。公理依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。固定基线的严谨性与教材叙事脚本均通过严格检查。

在 `formalization` 内可运行模块目标和对应索引验证。

```sh
lake build MathLibrary.Analysis.PowerSeriesInteriorCalculus MathLibrary.Analysis.DampedSincIntegral MathLibrary.Analysis.JordanSquareLinearization MathLibrary.Analysis.JordanRiemannSubstitution
python3 verify_sources.py --index MathLibrary/Analysis/SOURCE_INDEX.jsonl
```
