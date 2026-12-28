# 第15章：真实平稳移民种群与近临界Gamma极限

- 固定教材修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`；严格独立审核树 `083c09d9b60ecfa0da121702cf13f266519eb53b` 整章同字节。固定整章SHA256 `bb208f335f0a3058c74a9c2bfdba71d63a93034ace5e8266f6dc3259c97eca78`；当前整章SHA256 `aaba56ae596cbefb6f9b8ac86be090d87aa4e797adf9d890f0011bda83f11362`，仅先前第9行条件PGF补强，以下源区间精确同字节。
- [原文](/books/branching-processes/15_branching_immigration_gamma_and_stationary_limits.md)；[独立 Lean 模块](./ImmigrationStationaryLimit.lean)；[精确源索引](./ImmigrationStationaryLimit_SOURCE_INDEX.jsonl)。54真实公开声明，两个完整源对象。

## \tag{15.3}

- 原文37–42行 SHA256 `f4c7ee809732774ba3685bd50810e78542b495eef1cecbb98a23d28b6b0f38d6`；manifest locator `branching-processes/branching-immigration-gamma-and-stationary-limits/equation-15.3`；46声明。
- **完整：** 真实独立过去年龄批次的有限总种群，期望β/(1−m)，实际生成函数无限乘积及平稳恒等式、实际随机初始种群转移不变性、唯一性和共同年龄耦合。
- **语义核验：** 完整式15.3及其37–42行数学论证。固定独立IID完整标签树与相互独立任意有限整数移民批次概率律；过去独立年龄数组是实际 infinitePi（每个年龄为真实批次大小乘独立潜在祖先流）。从独立根真实世代期望m^j（已证通用递推，不作假设）到每批βm^j、实际单调扩展总和期望β/(1−m)；有限β与亚临界m<1得实际a.s.有限。自然部分和单调且在有限总和上有整数最大值，逐点最终等于自然总数（定义在异常零测度集亦给出整值）。真实独立年龄有限PGF乘积、DCT到实际总数PGF；非负且≤1的乘积转NNReal真正 HasProd 再转回实数，得原文无限乘积而非形式乘积。真实移民年龄0与移位乘积得 G(s)H(f(s))=H(s)。实际随机初始种群分布采用任意概率测度μ，和真实全时间 genealogy 独立乘积、人口推前，准确随机初始混合PGF。通过自然数可测单射嵌入ℝ≥0再用真实Laplace唯一性定理，证明PGF唯一决定实际分布，因此平稳PGF恒等式给真实一步转移不变性。普通迭代→1由有限均值一阶PGF缺陷几何收缩，任意μ（不要求有限初始均值）PGF连续；证明实际任意初态有限时刻PGF趋目标及任意不变概率律唯一。进一步构造实际共同年龄历史+独立随机初态完整树的概率空间，k时刻共同年龄截断加初始家族与真正 chronological law 同分布（由实际独立积、精确PGF因式及PGF唯一性）；目标变量为同一年龄历史真实无限总数。固定d初始根有后代的实际概率≤d m^k（扩展期望Markov），真实几何可和+Borel–Cantelli给初始根最终消失a.s.，任意有限随机初态由实际Fubini仍a.s.；年龄部分和最终等于目标a.s.，因此在所构造真实耦合上最终相等a.s.。无移民方差条件，无外加目标递推，不假设真实分布不变或唯一。

## 定理 15.2（平稳种群的近临界极限）

- 原文44–55行 SHA256 `9942a41159ab65919102fd54d4eeb727427a50fe3759194306715b44cbdba50d`；manifest locator `branching-processes/branching-immigration-gamma-and-stationary-limits/theorem-15.2`；8声明。
- **完整：** 近临界亚临界真实平稳种群 W_n/n 弱收敛到形状β/b、尺度b/|a|的实际Gamma概率律；β=0真实总种群a.s.恒零且目标Dirac0。
- **语义核验：** 完整定理15.2及式15.4（同一对象只计一次）。准确继承定理14.1的真实子代律序列有限前三阶阶乘矩、n(m_n−1)→a<0、b_n→b>0及统一三阶上界K，真实移民律有限一阶均值β且不要求二阶方差。每个 n 的实际无限年龄谱自然总人数是上方真实平稳概率律（充分大 n 亚临界；非亚临界有限前缀不影响极限）。实际有限年龄PGF乘积 vs 完整PGF直接差值控制：真实因子缺陷≤β θ m_n^j/n由有限均值几何缺陷和真实前批分枝权重界；非负因子≤1，有限乘积逐因子望远镜并求几何和，严格证明任意截断 k 的绝对尾差≤βθ m_n^k/[n(1−m_n)]，这比原文对数尾界直接等价地控制目标Laplace变换。真实 k=floor(nT)，前批15.1的实际有限年龄乘积→(1+c_T θ)^(−β/b)；n(1−m_n)→−a>0且 m_n^floor(nT)→exp(Ta)，t→∞ c_T→−b/a=b/|a|且剩余尾界趋零，按实际ε选择T后选择n严格交换两重极限。实际平稳人口计数除以n的概率推前 Laplace 等于真实无限PGF，所有非负θ收敛；目标为真实 Mathlib Gamma 密度推前（shape β/b、rate |a|/b，对应源scale b/|a|，前批已核验密度和Laplace）。β=0真实扩展年龄总数期望零，即使无亚临界条件亦a.s.为零，实际目标点质量0。最后调用已证非负实概率测度 Laplace 判据，得到实际 ProbabilityMeasure 弱收敛，而不止变换形式极限。

真正固定 Lean4.29.1 / Mathlib5e932f97 独立模块编译退出0；全部54公开声明真实逐个 #check / #print axioms 退出0，仅标准允许公理；精确源索引2对象/54声明。无占位、自定义公理，无共享聚合修改。未声称本章练习形式化；仅本地验证，不提交推送。
