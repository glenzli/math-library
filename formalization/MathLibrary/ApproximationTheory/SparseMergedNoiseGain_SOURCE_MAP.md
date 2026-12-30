# Approximation theory — Ch.72 actual merged weight exact noise amplification

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source object line79; exercise3 not yet counted.

- 79–79 theorem h-aee42e02ca948924: 对真实合并权重 w_x（存在显式实权重表示），实际噪声差等于公共网格加权和；绝对权重和给严格上界 δΣ|w_x|，实符号噪声逐点达到上界，零权重取任一符号，全部可达误差集存在精确最大值；常数响应给权重总和1及放大倍数至少1。 复用真实 nDW、sWeight、s_merged_weights 与常数响应，构造其逐项实数表示；真实 η=δ sign(w_x)，内核证明逐点范数及加权和达到界。仅锚定79行，不重复70–77组合粗界，不计尚未验证的数值例或完整Ex3。
