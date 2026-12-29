# 数学光学相干性：第二十二批局部形式化

固定来源 `37c3c1b29ead8fc126872ee508b73188422f7a03`；Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。前二十一批与共享入口保持不动。

**4 个完整新增原文对象**：24.3固定 x 的 Schur 最大命题；三道完整配对习题24.2、24.3、24.4。0 新 partial、0 mathlib-only。

- `FourCycleSchurCompletion.lean`：实际严格 x 圆盘强制边模严格小于1，两真实 PD 团块、有限重排 det 保持、实际 (y=B^*A^{-1}C) 及真实 determinant 三因子，给全体固定 x 的实际 PSD 竞争者最大及唯一性；原±1/2具体真矩阵，中心1/4、半径3/4、实际 A=I、P=Q=1/2、y=−1/2、det1/4。
- `FourCycleTangentExamples.lean`：真实正交单位列与真实 K=(I B C) 证实际四阶 Gram 完成 PSD，K 的实际右逆和两行上界证 rank2；真实外切唯一 x=0。原3/5、4i/5的半径12/25中心±12i/25、实际 y0,rk2；原1/√2临界中心±1/2、半径1/2、实际 y0,rk2，和3/4负边环的真实不可行严格区分。

完整来源、哈希、原题解配对及声明、公理在 `TWENTYSECOND_SOURCE_INDEX.jsonl`；局部锚 `../../source-anchors/book-mathematical-optical-coherence/22-four-cycle-schur-rank.md`。
