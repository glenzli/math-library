# #h-eb3f58022859f50b 抽象度量曲线长度的区间可加性（Mathlib 直接复用）

《点集拓扑》第179章命题179.1，固定原文及严格独审哈希见来源索引。这里只讨论任意抽象度量空间的曲线及有限分点的距离和。

命题 #h-e2acfebdfff3565e（度量曲线长度的切分可加性）：设 $a\le c\le b$，$\gamma:[a,b]\to X$ 是到度量空间的连续曲线，其长度为所有有限严格递增端点分点的距离和的上确界，允许长度为 $+\infty$，单点区间长度为零。则
$$\ell(\gamma)=\ell(\gamma|_{[a,c]})+\ell(\gamma|_{[c,b]}).$$

证明（标准库直接复用）。Mathlib 的 eVariationOn 精确对应上述扩展非负实数长度。标准 eVariationOn.eVariationOn_eq_strictMonoOn 将其表示为有限严格递增点列的扩展距离和；匿名 Lean 语义例进一步实际构造在分点序列缺少端点时才加入端点的严格递增序列，保持原分点与距离和，加入的端点距离项均非负，反向由严格分点是原上确界候选直接得出，故精确等于教材的端点分点上确界。edist_dist 和 ENNReal.ofReal_sum_of_nonneg 将有限扩展距离和精确识别为普通实距离和的嵌入。单点零长由 eVariationOn.subsingleton；区间加法由 eVariationOn.Icc_add_Icc 直接给出，定义域实闭区间的限制对应在同函数上取相应区间的变差。无需长度有限甚至无需曲线连续，因此涵盖原文的无限长度和端点边界；不新增重复命名定理。
