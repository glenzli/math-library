# #h-b9f0c97a1d7e4237 Ky Fan 奇异值部分和的迹变分

教材来源为《线性代数》修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 第168章。第7–11行定义 $r=\min(m,n)$、$1\le k\le r$ 与按非增排列的奇异值部分和 $s_k(A)$。第13–40行是本定理及证明。

定理 #h-8620bc204a6eb49c（Ky Fan 奇异值变分原理）。设 $A\in\mathbb C^{m\times n}$。让 $P\in\mathbb C^{m\times k}$ 和 $Q\in\mathbb C^{n\times k}$ 满足 $P^*P=Q^*Q=I_k$。则 $\operatorname{Re}\operatorname{tr}(P^*AQ)$ 和 $|\operatorname{tr}(P^*AQ)|$ 都有最大值 $s_k(A)$。可选同一对标架使 $P^*AQ$ 为按序的前 $k$ 个奇异值组成的对角矩阵。

证明对任意正交标架取 $B=PQ^*$。矩阵 $B^*B=QQ^*$ 幂等，故其特征值只可能是零或一。由 $P^*BQ=I_k$ 知 $B$ 的秩至少为 $k$，而 $B=PQ^*$ 给出反向界，所以 $B$ 的前 $k$ 个奇异值等于一、其余为零。迹经矩形循环换位后，对 $B$ 与 $A$ 应用 von Neumann 迹不等式，得到两种目标的共同上界。取 $A$ 的真实薄奇异分解，即使秩亏也用正交向量补足两侧标架。截取两组对应的前 $k$ 列便得到所述对角矩阵，因此两种最大值都达到。
