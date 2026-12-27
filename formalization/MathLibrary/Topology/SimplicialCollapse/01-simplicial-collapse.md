# 初等塌缩的 Lean 对应

已发布来源为 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的《简单同伦与初等塌缩》第一章和配对题解。[逐对象索引](SOURCE_INDEX.jsonl)保存原文位置、整文件和对象区间的 SHA-256，以及对应的 Lean 声明和传递公理。原样教材经 Math Workspace 0.16.0 `prepare` 检出零个原生稳定对象。以下锚点定位本页的形式化对照，教材仍按固定 Git 行区间定位。

定理 #h-269bbfad6a971ec5（有限单纯复形的初等塌缩）：设 $K$ 是有限顶点集上的抽象单纯复形，非空面 $\tau$ 的唯一上位极大单形为 $\sigma$，且 $\#\sigma=\#\tau+1$。删除 $\sigma,\tau$ 得到子复形 $L$。令 $v$ 是 $\sigma$ 中唯一不在 $\tau$ 的顶点，$m(x)=\min_{u\in\tau}x_u$。几何实现存在连续收缩 $r:|K|\to|L|$，以及从恒等映射到包含映射与 $r$ 之复合的同伦 $H$。它在 $|L|$ 上恒定于起点。在 $|\sigma|$ 上，$\tau$ 的每个坐标减少 $t m(x)$，对顶点的坐标增加 $t\#\tau\,m(x)$，其余坐标为零。

证明 [Barycentric.lean](Barycentric.lean)构造坐标轨迹，验证连续性、非负性、总和为一及终点至少有一个自由面坐标为零。[ElementaryCollapse.lean](ElementaryCollapse.lean)复用 Mathlib 的 `PreAbstractSimplicialComplex` 和 `stdSimplex`。前者记录非空面，符合教材空面不贡献任何实现点的约定。实现是各闭单形之并，已在 Lean 证明等价于教材的正支撑判据。原文的唯一极大面和余维一条件用于证明任何包含 $\tau$ 的面只能是 $\tau$ 或 $\sigma$，由此证明删除后的面族向下封闭。保留部分与删去单形的交集恰由 $m=0$ 给出。在两个闭子集上粘合后，终点落入保留部分，且所得连续收缩在包含的像上是恒等。Mathlib 的 `ContinuousMap.HomotopyRel` 表达逐点固定条件。该证明对应教材定理 1.3。

命题 #h-c6cbc3e10044c2a0（自由三角面上的四面体轨迹）：四面体按 $a,b,c,d$ 排列，以 $abc$ 为自由面。若 $x=(1/10,3/10,2/10,4/10)$，则半时刻为 $(1/20,1/4,3/20,11/20)$，终点为 $(0,1/5,1/10,7/10)$，属于 $bcd$ 的相对内部。若 $y=(1/5,1/5,0,3/5)$，则 $y$ 属于保留面 $abd$，且整个轨迹固定 $y$。

证明 [Tetrahedron.lean](Tetrahedron.lean)在 $\operatorname{Fin}(4)$ 上验证所取三角面为自由面，求出 $x$ 的自由面最小坐标并代入同一个轨迹。终点的三个面内坐标严格为正，Lean 在该面的仿射张成中构造正性开邻域，证明 Mathlib 的 `intrinsicInterior` 判据。原题与解答分别以 `ch01-ex02` 和 `ch01-sol02` 定位。

## 重放

验证使用的 Lean 版本为 4.29.1，Mathlib 修订为 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。使用隔离的 Lake 工程以警告为错误构建三个模块，重放索引所列 30 个声明，并逐条检查三个模块中的 62 个内核声明。传递公理限于 Lean 的标准公理 `propext`、`Classical.choice` 与 `Quot.sound`。练习条目同时核对题面、全部指定结论和原解答。其余教材对象在本批范围之外。
