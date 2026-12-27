# 有限 Rips 过滤的对应与几何实现

依据 Git 修订 `9f0c9e56408130fd65943089b0c48ad719e2cf41` 的《Morse 理论》第二十一章及练习 21.3 的配对解答。[逐对象索引](SOURCE_INDEX.jsonl)记录原文区间、两套 SHA-256、对应声明和传递公理。原样章节与选定题解块经 Math Workspace 0.16.0 `prepare` 检出零个原生稳定对象。下文的锚点定位本页的形式化对照，教材仍按固定 Git 行区间定位。

定理 #h-2664a2b6a187a84d（相邻顶点映射的几何实现同伦）：给定有限顶点集上的抽象单纯复形 $K,L$ 和两个单纯映射 $f,g:K\to L$。若对每个非空单形 $\sigma$，$f(\sigma)\cup g(\sigma)$ 是 $L$ 的面，则 $|f|,|g|:|K|\to|L|$ 之间存在连续同伦。

证明 [GeometricMaps.lean](GeometricMaps.lean)复用[重心坐标几何实现](../SimplicialCollapse/ElementaryCollapse.lean)。顶点映射把每个像顶点的坐标定义为其原像纤维上的坐标和，允许多个顶点映到同一顶点。相邻条件把两个像放入同一闭单形。同伦以 $t\in[0,1]$ 作凸插值，整条轨迹留在该单形。这个结果给出引理 21.1 的拓扑对应；该引理所述的正规化单纯链棱柱及其边界恒等式仍待形式化。

定理 #h-b6d0c4bdb89323cb（满射拉回的层级截面与实现同伦等价）：给定有限顶点集间的满射 $p:V\to W$ 和 $W$ 上的拟度量。在 $V$ 上使用拉回距离 $d(pu,pv)$。可选同一个截面 $s:W\to V$ 用于所有阈值，使 $p,s$ 逐层为单纯映射并与层间包含相容。逐层有 $ps=\mathrm{id}$，$sp$ 与恒等映射相邻。每一阈值上的两个几何实现同伦等价。

证明 [Filtration.lean](Filtration.lean)用有限非空面上的两两距离界定义过滤，包含对角点对以实现负阈值为空的约定。单形属于拉回复形等价于投影像属于目标复形。截面在投影下还原每个点，故截面复合投影的像和原面之并仍投影到同一个面。面映射和几何实现映射的自然性均对应同一顶点映射产生的包含方块。[GeometricMaps.lean](GeometricMaps.lean)把相邻性变成连续同伦，对应的两投影各给出 Mathlib 的 `ContinuousMap.HomotopyEquiv`。命题 21.2 的持久同调自然同构及条带相等仍待将这些映射与同调函子对接后形式化。

定理 #h-0e5f812bcc45e4c5（对应失真与共同顶点集的阈值位移）：设 $X,Y$ 是非空有限拟度量空间，$\mathcal R$ 是两投影均满射的对应。对公共顶点集上两种拉回距离，任一面按两种距离取出的直径之差的绝对值至多为失真 $\delta$。实数 $\epsilon$ 使每个阈值 $r$ 上有 $\mathrm{VR}^{X}_{r}\subseteq\mathrm{VR}^{Y}_{r+\epsilon}$ 和 $\mathrm{VR}^{Y}_{r}\subseteq\mathrm{VR}^{X}_{r+\epsilon}$，当且仅当 $\delta\le\epsilon$。

证明 [Correspondence.lean](Correspondence.lean)从所有公共顶点对的有限最大值构造失真，验证最大值取得、两种直径差和双向包含。反向以每个二点面各自出现的阈值测试包含关系，恢复两种距离差的上界。直径采用 Mathlib 的 `Metric.diam`。它们对应定理 21.3 证明中用于比较两个过滤的部分；条带瓶颈稳定性及其 Gromov–Hausdorff 推论仍待形式化。

命题 #h-90418482e4dfcfe7（重复点的两个 Rips 层）：将两点空间的一个点 $a$ 复制为 $a'$，令同一纤维上的距离为零，异纤维上的距离为一。在 $r=0$，各个非空面恰为 $\{a,a'\}$ 或 $\{b\}$ 的非空子集。在 $r=1$，每一个非空子集都是面。

证明 [DuplicatedVertex.lean](DuplicatedVertex.lean)直接检查 $r=0$ 的纤维条件和 $r=1$ 的全部点对距离。对应练习 `ch21-ex03` 和解答 `ch21-ex03-answer` 的面表部分。零维非空条带的判定仍待形式化。

## 重放

隔离 Lake 工程在 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 上，以警告为错误构建四个新模块，并从已发布版本重建所用的两个几何实现依赖模块。逐对象索引采用四条部分覆盖记录，重放 44 个声明的公理报告，并另行核查全部 100 个新内核声明。传递公理限于 Lean 的标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。Math Workspace 的四个对照锚点对应九个声明，构建、锚点核验、覆盖与依赖检查通过。
