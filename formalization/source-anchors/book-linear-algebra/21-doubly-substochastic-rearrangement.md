# #h-d3930a5736069f69 双次随机矩阵的加权重排与严格取等

引理 #h-f49ddef87607ab98（双次随机矩阵的加权重排）：设 $M=(m_{ij})\in\mathbb R^{r\times r}$，所有元素非负，且每一行、每一列的元素和均不大于 $1$。若 $a_1\ge\cdots\ge a_r\ge0$、$b_1\ge\cdots\ge b_r\ge0$，则
$$
\sum_{i,j=1}^r a_i b_j m_{ij}\le\sum_{i=1}^r a_i b_i.
$$
若两序列均严格递减且末项严格正，取等当且仅当 $M=I_r$。

证明：在两列末尾接零，取差分 $\alpha_k=a_k-a_{k+1}$、$\beta_\ell=b_\ell-b_{\ell+1}$。展开两次尾和，得到左端为各矩形前缀和 $S_{k,\ell}=\sum_{i\le k,j\le\ell}m_{ij}$ 按 $\alpha_k\beta_\ell$ 加权之和。每个矩形和同时受行数 $k$ 与列数 $\ell$ 控制，因而不超过 $\min(k,\ell)$。这是同一矩形在单位阵上的和；代入即得上界。严格递减与末项为正使所有差分为正，取等时每个矩形前缀和都等于单位阵的对应前缀和。沿两个指标分别取相邻前缀差，就还原每个矩阵元素，从而得到 $M=I_r$。单位阵直接取等。$\square$

教材来源为 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中 `books/linear-algebra/167_von_neumann_trace_inequality.md` 的第 9–30 行。第 5–7 行给出双次随机条件。
