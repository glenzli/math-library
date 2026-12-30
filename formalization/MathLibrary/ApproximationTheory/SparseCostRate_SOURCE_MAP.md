# Approximation theory — Ch.72 actual node-count sharp fixed-rule rate and complete exercise 4

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source object lines92–97, exercise4 lines137–141 and full answer3992–4009.

- 92–97 theorem h-b6192445b2b1e02d: 实际全部稀疏采样节点数 N_L=rN d L 固定d>0,s>1的双边阶，log N_L 与 L+1 双边正比例；实际 xWorst 为真实函数类与固定规则A_L的无噪上确界，对所有 M≥0 和 L≥2d 具有正双边常数乘 M N_L^(−s)(1+log N_L)^((s+1)(d−1))。 真实网格包含坐标轴2^L节点，已验真实 rN 上下界、xWorst 实余弦下界与上界；对数单调、实幂缩放和正双边常数精确证明变量代换，无一般算法最优主张。
- 137–141 exercise h-14b9fc25da1dea38: 完整配答：真实网格数上下界、1+log N_L 与 L+1、2^(−sL) 与 N_L^(−s)(L+1)^(s(d−1)) 的严格双边比较、真实固定规则最坏误差目标级。实际见证在A_L上误差正，但存在同网格数据规则对此见证精确，揭示该构造自身不证明一般算法下界。 完整复用真实函数类和节点基数、真实实余弦见证与零积分，构造另一个合法数据规则对此单一见证精确，不声称全算法下界或同网格全类更优；严格量词和全配答。
