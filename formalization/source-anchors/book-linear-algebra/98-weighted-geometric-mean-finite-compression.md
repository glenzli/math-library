# #h-ba6151d5ec89df32 加权几何平均的有限压缩族

教材来源为 Git 修订 `edd2a3f106ca87463bbfa730263d661441184c3f` 的 `books/linear-algebra/178_geometric_mean_joint_concavity_and_compressions.md` 第 76–106 行；第 70–74 行定义有限压缩和及其正定条件。

定理 #h-6cd18a9438100cb8（加权几何平均的有限压缩族）。对任意有限族 $S_j\in\mathbb C^{n\times k}$，令 $\Phi(T)=\sum_jS_j^*TS_j$。若 $\sum_jS_j^*S_j\succ0$ 且 $A,B\succ0$，则 $\widehat A=\Phi(A)$、$\widehat B=\Phi(B)$ 都正定，且对 $0\le t\le1$ 有
$$
\Phi(A\#_tB)\preceq\widehat A\#_t\widehat B .
$$
在 $t=0$ 和 $t=1$ 时成立等号。

**证明。** 有限压缩和是线性的，且各压缩的半正定性相加。对任意 $z\ne0$，Gram 和的正定性迫使某个 $S_jz$ 非零；因此对正定的 $T$，$\sum_j(S_jz)^*T(S_jz)>0$，从而 $\Phi(T)$ 正定。令 $R=A^{1/2}$、$P=\widehat A^{1/2}$、$C=R^{-1}BR^{-1}$，取 $V_j=RS_jP^{-1}$。计算得 $\sum_jV_j^*V_j=I_k$ 及 $\sum_jV_j^*CV_j=P^{-1}\widehat B P^{-1}$。对中间指数，在全部区块上取同一个实际矩阵 $C$，应用第 176 章的有限族压缩 Jensen 不等式。以 $P$ 作合同后，两侧分别为 $\Phi(A\#_tB)$ 和 $\widehat A\#_t\widehat B$。在两个端点，实际加权几何平均分别还原为其两个输入，给出等号。
