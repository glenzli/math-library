# Exercise 35.2 — actual rotating normal frame and invariant tube Jacobian

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter 35 lines 60–64, paired answer 1925–1929, context 5–11 and 13–18. True Euclidean tube map and partial derivatives, genuine rotating frame and normal-plane derivative term, exact signed/absolute determinant and curvature pairing invariance.

完整原题和配答：在真实三维EuclideanSpace中定义实际曲线和两法向字段的管参数映射，实际旋转法标架的cos/sin坐标，证明新旧横向坐标变换严格表示同一个实际空间点且圆盘半径不变；证明旋转后两法向仍正交单位且垂直实际速度。使用真实普通/向量导数、cos/sin链法则和乘积法则，逐项证明额外转动角所产生的导数恰为−φ′b′N₁+φ′a′N₂，实际属于两原法向张成的子模、垂直切向。法盘两个参数实际导数确为法基向量，因而三真实导数的Jacobian为实际三向量行列式。直接严格展开并证明行列式在法向项剪切及二维旋转下乘cos²+sin²=1，因而原坐标与新坐标同一点的真实有符号及取绝对值Jacobian都不变；再对任意实际曲率向量双线性展开证明同时转动原法基和横向坐标的曲率内积不变，从而直接验证源公式(35.1)的因子1−κ·z不变。原题只要求局部可微旋转，因此采用点态可微的更一般真实假设，不要求全局法基、不假设总体管重心或全局单射定理。

Exact source SHA256: 7d733e86c49b6e4fb551b3b88a6659e04885ed51ca0f17e0d48fcec0b9c3e581

Exact paired answer SHA256: cd1c1d6271e640e574cdb0f7a15fd82c88774dac7fdcdebca2197ebec964d2b5
