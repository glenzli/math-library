# 《点集拓扑》完备精确中点空间的真实测地线

固定教材对象：定理180.3（71–84行）。
固定 Git `9619e946769a296c10806867a75ce91b94ef6b4c`、独立严格第二轮审核
`math1227-audit-point-set-topology-second-pass-169-180-done`（结果树
`22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前整页字节一致。
整页 SHA-256 `b1bf578f77063a9277aa243690c8f63185de2828a1ea2798ca553f0e834f3d72`；
原测地线定义16–22行 SHA-256 `b74983aeb770d7fa6be402163952534b19c6da92cae8063e54f09c9ff82b65da`；
定理与证明71–84行 SHA-256 `7f838ffee56ca852ec37a2eb26f6fbf8dfe183a3375c0fd440a8330cccbcf76f`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定源锚 h-92f8956b3331a8b2](../../../source-anchors/book-point-set-topology/18003-exact-midpoint-geodesic.md)。

## 完整语义

设 `X` 是任意完备度量空间，且每对点 `x,y` 有一点 `z`
满足 `dist x z = dist x y / 2`、`dist z y = dist x y / 2`。
不要求紧性、真度量、预先存在连续路径或唯一中点。

[实际 Lean 模块](../ExactMidpointGeodesic.lean) 中固定任选中点函数 M；
递归二分参数构造真实近似值，零层取左端点。以 D 为端点距离：

- `approx_ends`：从首端到第 n 层近似值的距离 ≤ Dt，
  从近似值到末端距离 ≤ D(1-t)+D/2^n。
- `approx_dist_le`：任意同层有序两参数 s≤t，
  对应距离 ≤ D(t-s)+D/2^n；跨半区亦由真实中点三角不等式证成。
- `approx_tail`：第 n 层与任意更细层在同参数的距离 ≤ D/2^n。
  因此逐点真实 Cauchy，完备性给出逐点极限。
- `normalized_geodesic`：极限给实际 `[0,1]` 上函数，保留双端点；
  误差趋零和 (x, α(s), α(t), y) 三角不等式强制
  `dist (α s) (α t) = dist x y * dist s t`。
- `exists_geodesic`：当 D>0 以 t/D 归一化，获得原闭区间 [0,D]
  上真实函数，指定端点为 x,y，任意实区间点的实际距离完全相等；
  D=0 取常值，实际区间仅一端点，等式仍成立。

原文以二进分点的显式一致赋值再连续延拓。此处采用同样的精确
二分原则但以左端点近似值的 Cauchy 极限直接实现；
未单独形式化原证明所用二进分点集合及其指定网格的显式赋值，
完整形式化编号定理与其距离缩放结论。
Mathlib 未找到相同完整命名定理；复用其基础 Cauchy 判别、完备性、
几何幂趋零、距离连续和滤子极限，不重复标准证明。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1645 jobs 实际构建通过无源警告；4个外部真实语义实例全部实际编译：
一般实际 Isometry 与 Continuous 及端点；原单位区间精确距离和端点；
零距离单点区间；真实实数的中点构造及区间等距。
2个公开锚定声明、9个私有辅助声明全部实际公理回放，仅标准
Classical.choice、Quot.sound、propext。

新书域页 `book-point-set-topology/18003` 独立正式结构零错误和警告，
issueCount=0；相邻三页18001–18003实际隔离结构扫描亦为零错误警告，三页issueCount全0（此邻页扫描仅结构，不重复声称旧证明编译）。来源索引1个完整教材对象2声明实际核验。
仅本场新增独立四工件，不改旧18001/18002、共享入口、受限范围或旧冲突。
未提交或推送。
