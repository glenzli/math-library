# #h-9758608bfe284c2b Čech 完备空间的 Baire 性（Mathlib 直接复用）

教材《点集拓扑》第186章定理186.1，固定原文及严格独审哈希见来源索引。实际 Gδ 紧化的 Baire 性通过 Mathlib 已有标准 Baire 定理直接得到，不新增同义命名定理。

定理 #h-3e8a879716b37819（Čech 完备空间是 Baire 空间）：设拓扑空间 $X$ 非空且存在紧 Hausdorff 空间 $K$ 与稠密拓扑嵌入 $e:X\to K$，使 $e(X)$ 为 $K$ 中 Gδ 集。则 $X$ 为 Baire 空间，即任意可数族在 $X$ 中稠密的开集 $V_n$ 的交在 $X$ 中稠密。

证明（标准库直接复用）。紧 Hausdorff 空间是局部紧 R₁ 空间，因此 Mathlib 已有 IsGδ.of_t2Space_locallyCompactSpace 直接使实际子空间 $e(X)$ 为 Baire。Topology.IsEmbedding.toHomeomorph 将原嵌入识别为到其实际像的同胚；对其逆使用 Homeomorph.baireSpace 得到 $X$ 的 Baire 性。BaireSpace.baire_property 给真实可数稠密开集交的稠密性。三个匿名 Lean 例分别检查具体 Gδ 紧化、原文存在紧化的全量词形式以及任意可数稠密开集交。源索引记录标准声明、公理与原文，不创建重复命名定理。
