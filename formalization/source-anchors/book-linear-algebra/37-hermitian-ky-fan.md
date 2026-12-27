# #h-227db0ac3255e47d Hermitian 迹变分与加法谱优序

教材来源为《线性代数》修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 第173章。特征值为实数，按非增顺序排成 $\lambda_1(A),\ldots,\lambda_n(A)$。令 $S_k(A)$ 是前 $k$ 项之和。

定理 #h-1baf06213047861f（Hermitian 压缩的迹变分）。设 $A$ 为 Hermitian 矩阵，$1\le k\le n$。在 $P^*P=I_k$ 的标架 $P$ 上，所有 $\operatorname{tr}(P^*AP)$ 都为实数。其最大值是 $S_k(A)$，最小值是末 $k$ 个特征值之和，两者分别由对应的特征向量标架达到。

证明在正交特征基 $u_i$ 中展开迹。若 $P$ 的列为 $v_j$，则压缩迹为 $\sum_i\lambda_i c_i$，其中 $c_i=\sum_j|\langle u_i,v_j\rangle|^2$。Bessel 不等式给 $0\le c_i\le1$，Parseval 恒等式给 $\sum_i c_i=k$。用按降序排列的加权前缀和界得到最大值上界。将下标反序并取负应用同一界，得到最小值下界。分别选首 $k$ 个与末 $k$ 个特征向量为列，对应的迹达到这两个界。

推论 #h-e62b79a60c249a1c（加法的谱优序）。对任意同阶 Hermitian 矩阵 $A,B$，$\lambda(A+B)\preceq_{\mathrm{maj}}\lambda(A)+\lambda(B)$，其中两侧的特征值序列都按非增顺序书写。

证明取达到 $A+B$ 前 $k$ 项特征值和的标架。在同一标架上，$A+B$ 的压缩迹等于 $A$ 与 $B$ 的两个压缩迹之和，并分别用前缀和上界控制。$k=0$ 时两边和均为零。所有特征值的和等于矩阵的迹，因此 $k=n$ 时由迹加法给出等号。
