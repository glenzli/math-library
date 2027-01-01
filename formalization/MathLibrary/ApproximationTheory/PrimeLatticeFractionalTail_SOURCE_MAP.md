# Approximation Theory — Ch80.3 concrete mixed-weight zeta tail estimate

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Source L80–85, anchor h-4dae9be63c4d7480.

对于真实箱外频率逆权重质量 Σ_{||k||∞>K} w(k)^{-1}，K≥1 为整数且每坐标 s_j>1/2，有 Σ_{||k||∞>K} w(k)^{-1}≤Σ_j [2K^{1−2s_j}/(2s_j−1)]·∏_{i≠j}(1+2ζ(2s_i))。 以已验收实际 lFracFullTail（坐标 natAbs> K 的存在条件，等价有限坐标 sup 范数阈值）为左侧。严格计算 x^{-2s} 在 (K,∞) 的实际 improper integral，并对正整数 K+n+1 的右端点和用单调积分比较，再由非负部分和上界推真正无穷和。定义实际整数坐标尾部 mask，证明非负、可和、偶性，正负整数拆分并精确重索引正整数尾和（前 K 项为零），得到 2K^{1−2s}/(2s−1)。每一超界坐标的全频率权重 indicator 精确分解为该坐标 masked factor 与其它原逆权重因子；真实可和多坐标有限乘积交换得到坐标质量的真实一维级数乘积，使用已验收 1+2ζ(2s_i) 真实和。逐频以非负坐标 indicator 和控制箱外 indicator，真实无穷和与有限坐标和交换，得到坐标并集上界；其它坐标级数非负，代入实际一维积分测试界得原公式，未宣称精确等于并集质量。L87 的显式最终误差证书可由 L78 原截断区间和此式之后单列。
