# 练习12.5：真随机树直径粗上界及根高比较

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，原题94–98、配答 SOLUTIONS.md 813–817、直接上下文32–36、52–66。稳定锚 h-ccc229b0a51ae5d7。

| 原文及配答义务 | 实际 Lean 证据 |
| --- | --- |
| 真图直径与真实根高、达到最大值、实际无序对与非根见证 | actualTreeDiameter, actualRootHeight, diameter_dist_le, diameter_large_has_unordered_pair, rootHeight_large_has_other_vertex |
| 真图均匀有限概率并集、(12.6)和空事件 | uniformTreeProb_finset_union, treeDiameterTail_union_exact, treeRootHeightTail_union_exact, treeRootHeightTail_lower_exact, treeDiameterTail_zero, treeRootHeightTail_zero |
| 真实 Gaussian 尾、ceil阈值指数估计、choose(n,2)≤n²/2 | distanceTailProduct_gaussian_sq_bound, treeDiameterTail_gaussian, treeRootHeightTail_gaussian, treeLogDistanceThreshold_gaussian, choose_two_real_upper |
| 直接精确上界及 b>2 极限 | treeDiameterLogTail_bound, treeLog_bound_decay, treeDiameterLogTail_tendsto |
| 真实根高上界 b>√2、diam≤2H、ceil事件与 b>2√2 极限、严格常数比较 | treeRootHeightLogTail_bound, treeRootHeightLogTail_tendsto, actualDiameter_le_two_height, diameterLogTail_le_height_half, treeDiameterLogTail_via_height, diameter_threshold_constant_improved |

真实图度量、真实无序对及真实有限概率、原两条粗上界与严格阈值常数完整；不虚称直径精确尺度。固定 Lean4.29.1/Mathlib5e932f97，原源、配答、公理见 JSONL。
