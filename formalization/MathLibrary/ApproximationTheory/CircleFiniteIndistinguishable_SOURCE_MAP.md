# Approximation theory — Ch.66 finite sampling lower bound source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: §66.3 and paired exercise3. Actual entire ±h in the given class, nodes indistinguishable, exact target norm, all deterministic algorithms and probability-integrated randomized expected worst error. Extended supremum avoids any bounded-output assumption. Other Ch66 sections/exercises not counted. Frozen Ch65.1 reused without additional count. No shared entry change.

- 64–78 theorem h-65cdeb5356b00676: 真实有限节点上 ±h 的相同零数据、真实全纯有界先验类及目标闭圆盘精确范数 M(sᴺ+rᴺ)/(Rᴺ+rᴺ)，每一任意确定性恢复规则的必要最坏误差下界；有噪模型同样包括零噪声。 直接构造实际 entire 多项式函数 h(z)=M(zᴺ−rᴺ)/(Rᴺ+rᴺ)，并在 D_R 逐点验证先验，实际 uRoot 幂给 N 个节点数据全零。真实 tWitness=s exp(iπ/N) 使 zᴺ=−sᴺ，三角上界精确达到。tErr 用扩展非负 supremum 包括任意（甚至无界）恢复输出，不假定额外光滑或有界；实际两误差之和及最大值下界见配答3，噪声允许含零。
- 135–139 exercise h-c30dc4dfc61c17b9: 对任何相同数据输出，包括任意非解析甚至无界恢复函数，真实两误差和≥2B、最坏误差≥B；随机规则的两种真实期望误差最大值也≥B，B=M(sᴺ+rᴺ)/(Rᴺ+rᴺ)。 给同一个零数据的正负整个解析函数，取实际外圆达界点，三角不等式逐次给 2B ≤ E_++E_-；映入真实 ENNReal 闭盘 supremum，从和下界推出 max 下界。随机规则使用真实概率测度非负积分，在误差可测（期望须定义）下积分逐次和不等式与线性性，得到 max 期望下界；不依赖算法具体形式，也不声称与噪声极小极大误差精确相等。
