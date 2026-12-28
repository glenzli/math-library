# #h-3bf034956ac94f94 加权几何平均的矩形压缩

教材来源为 Git 修订 `d1e45e69f6cb741d3fef8738b2c638d38ab08f17` 的 `books/linear-algebra/178_geometric_mean_joint_concavity_and_compressions.md` 第 39–66 行。

定理 #h-259901475f70d2e8（加权几何平均的矩形压缩）。设复 Hermitian 矩阵 $A,B$ 正定，矩形矩阵 $S\in\mathbb C^{n\times k}$ 的秩等于 $k$。令 $\widehat A=S^*AS$、$\widehat B=S^*BS$。两者正定，且对 $0\le t\le1$ 有
$$
S^*(A\#_t B)S\preceq\widehat A\#_t\widehat B .
$$
当 $t=0$ 或 $t=1$ 时取等。若 $S$ 方阵可逆，也成立等号。

**证明。** 秩–零度定理给出 $z\mapsto Sz$ 的单射性。对任意非零 $z$，$Sz\ne0$，所以两个压缩的二次型都严格为正。对中间指数，取 $R=A^{1/2}$、$P=\widehat A^{1/2}$、$C=R^{-1}BR^{-1}$ 与 $V=RSP^{-1}$。由 $R^2=A$、$P^2=\widehat A$ 得 $V^*V=I_k$。代入 $V$ 得到 $V^*CV=P^{-1}\widehat B P^{-1}$。用分数幂的矩形压缩不等式，再以 $P$ 作合同，得到所需的 Loewner 比较。端点用加权几何平均分别等于第一、第二输入。方阵可逆时，已证矩阵透视合同等变性作用在正确顺序 $(B,A)$ 上，给出等号。
