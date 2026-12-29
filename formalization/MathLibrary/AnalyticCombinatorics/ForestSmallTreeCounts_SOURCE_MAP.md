# 练习15.2：真实单点二点分量均值及联合事件

固定来源 e220767828d33e502f6a20625a7aa0440976984a，原63–67，配答929–933，锚 h-875b616f5b6ceb8a。唯一独立练习完整 proved。

| 真义务 | Lean |
| --- | --- |
| 真实归一剩余 profile 的一坐标实际边缘律 | forestSmallTreeCoordinatePMF, forestSmallTreeCoordinatePMF_eq |
| 实际任意非负 Poisson rate 一阶矩真正 HasSum | forestPoisson_first_hasSum, forestSmallTreeCoordinate_mean_hasSum |
| 真实原单点与二点率和均值 | forestSmallTreeRate_one_two, forestSmallTreeCount_means |
| 整个真实 profile 事件质量、其他尺度不限，实际精确概率 | forestSmallTreeNoSingletonOneDouble, forestSmallTreeNoSingletonOneDouble_exact |

复用刚验收真实 Finsupp PMF 及有限独立投影，与原题及配答全部一致。固定 pinned 目标 strict、真实公理、源/答和锚验证，不重跑全工程。
