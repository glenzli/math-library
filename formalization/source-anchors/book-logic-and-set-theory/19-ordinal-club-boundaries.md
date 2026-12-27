# #h-3c1621e6d3f129a0 奇异初始序数的无交 club 与尾段对角交

习题 #h-70f0d860d92be5a4（奇异基数处的无交闭无界集）：在实际初始序数 $\kappa=\aleph_\omega$ 中，构造一对没有交点的闭无界集，并证明此处正则性条件失效。

解答 #h-aa9b7d1c70b1968f（对应 @h-70f0d860d92be5a4）：取偶、奇有限指标的实际初始序数集合 $C_0=\{\aleph_{2n}:n\in\mathbb N\}$ 与 $C_1=\{\aleph_{2n+1}:n\in\mathbb N\}$。实际 aleph 的极限连续性使两集合各自在 $\aleph_\omega$ 中无界；任给 $\delta<\aleph_\omega$，取某个更高的该奇/偶序列项，其下所有指标必有限，故序列在 $\delta$ 下的交集有限。若其非空有限交集上确界为 $\delta$，最大元必为 $\delta$，但交集中所有点严格小于 $\delta$，矛盾；若为空，上确界为零，不是非零极限点。因此真正的闭无界条件成立。实际 aleph 编号严格递增，奇偶自然数不同，所以集合互不相交。由实际初始序数共尾性公式 $\operatorname{cf}(\aleph_\omega)=\aleph_0<\aleph_\omega$，故非正则，定理19.2不适用。

习题 #h-7ac3af9736b31530（第一不可数初始序数上的尾段对角交）：设 $C_i=\{\alpha<\omega_1:i+\omega\le\alpha\}$，$i<\omega_1$，求真实对角交 $\Delta_{i<\omega_1}C_i$。

解答 #h-ac89a961f03cfc66（对应 @h-7ac3af9736b31530）：结果为 $\{\alpha<\omega_1:\alpha=0\lor\alpha\text{ 是非零极限序数}\}$。零真空符合约束；若 $\alpha=\beta+1$，取 $i=\beta$，严格有 $\beta+1<\beta+\omega$，故不符合。在非零极限 $\alpha$，对每个 $i<\alpha$ 及自然数 $n$ 有 $i+n<\alpha$，从序数右加法的极限连续性得到 $i+\omega\le\alpha$，故符合全部之前指标的约束。Lean 先证明任意初始序数域的相同精确等式，再直接特化为真实 $\omega_1$；不依赖额外正则性假设。

边界：明确验证原练习 19.4、19.5 的完整指定示例、精确结论和实际配对题解，不重新计入19.2/19.3的既有一般定理，也不将外部 Lean 标准公理解释为内部无选择证明。
