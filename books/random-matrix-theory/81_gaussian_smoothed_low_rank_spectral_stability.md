# 第八十一章　低秩改动会不会毁掉整片复谱：高斯平滑后的替换原理

对 Hermitian 阵，低秩差异不会显著改变经验谱分布，甚至有直接的秩界。非正规矩阵却可因秩一改动让整份谱从圆周塌缩为原点。如何在拥有小规模低秩差异的矩阵之间比较平面谱？上一章告诉我们可以比较对数势；对移位矩阵的奇异值，秩不等式仍然可用；第七十九章则提供把小奇异值截断去掉的统一高斯扰动估计。三者结合便可证明固定强度归一化高斯平滑下的低秩谱稳定性。

## 81.1　为什么直接的复谱秩界不成立

记 $e_1,\ldots,e_n$ 为坐标单位向量。令 $S_ne_j=e_{j+1}$ 对 $j<n$ 成立，$S_ne_n=0$。它是严格下三角的幂零移位矩阵，全部特征值为零。添加秩一项 $e_1e_n^*$ 得 $T_n=S_n+e_1e_n^*$，成为循环移位酉矩阵；由 $T_n^n=I$ 且每个 $n$ 次单位根都有对应的离散 Fourier 特征向量，其谱为全部 $n$ 次单位根。

于是 $\nu_{S_n}=\delta_0$，而 $\nu_{T_n}$ 弱收敛至单位圆周的均匀概率。二者只差秩一，且 Frobenius 范数平方除以 $n$ 均至多一。说明在非正规矩阵中，不能把实轴特征值的秩比较直接改成复谱比较。以下转向奇异值：它们有变分刻画，仍能受秩比较控制。

## 81.2　奇异值的秩比较与截断对数

**引理 81.1（奇异值计数的秩界）。** 对任意同型的 $n$ 阶复方阵 $B,C$，若 $\operatorname{rank}(B-C)\le r$，则对任意 $t\ge0$，
$$
\left|\#\{j:s_j(B)\le t\}-\#\{j:s_j(C)\le t\}\right|\le r.
\tag{81.1}
$$

**证明。** 令 $E$ 为 $B^*B$ 的不超过 $t^2$ 的谱子空间，维数 $k$ 即 $B$ 的不超过 $t$ 的奇异值个数。对任意 $x\in E$，$\|Bx\|\le t\|x\|$。而 $F=E\cap\ker(B-C)$ 维数至少为 $k-r$，且在 $F$ 上 $Cx=Bx$，同样满足 $\|Cx\|\le t\|x\|$。对 $C^*C$ 用 Courant–Fischer，至少有 $\max(0,k-r)$ 个特征值不超过 $t^2$，即 $C$ 有至少如此多个不超过 $t$ 的奇异值。交换 $B,C$ 得反向不等式。证毕。

设 $\mu_B,\mu_C$ 为它们的经验奇异值测度。对 $0<\varepsilon<1<R$，定义有界截断函数 $\ell_{\varepsilon,R}(s)=\log(\max(\varepsilon,\min(s,R)))$。有表示
$$
\ell_{\varepsilon,R}(s)=\log\varepsilon+\int_\varepsilon^R \mathbf1_{\{s>t\}}\frac{dt}{t}.
$$
将 (81.1) 除以 $n$，代入上式积分，可得
$$
\left|\int \ell_{\varepsilon,R}\,d\mu_B-\int\ell_{\varepsilon,R}\,d\mu_C\right|
\le\frac rn\log(R/\varepsilon).
\tag{81.2}
$$
至此都是确定性不等式，且只控制截断后的对数；不说明真正的对数势在任意低秩改动下稳定。

## 81.3　固定强度高斯平滑后的平面谱比较

设两列确定方阵 $M_n,N_n$ 满足
$$
\operatorname{rank}(M_n-N_n)=r_n=o(n),\qquad
\sup_n\frac{\|M_n\|_F^2+\|N_n\|_F^2}n<\infty.
$$
取同一张标准复 Ginibre 矩阵 $G_n$ 用于两者的高斯平滑：
$$
A_n=M_n+\frac1{\sqrt n}G_n,\qquad
B_n=N_n+\frac1{\sqrt n}G_n.
$$
对任意固定移位 $z$，差 $(A_n-zI)-(B_n-zI)=M_n-N_n$ 的秩恰是 $r_n$，同时两张移位矩阵都符合第七十九章所需的独立高斯条目扰动模型。共同使用噪声是这里的一个实质耦合假设；不能将任意两张独立噪声样本之差也当成低秩。

**定理 81.2（高斯平滑的低秩替换原理）。** 对任意有界连续实函数 $f:\mathbb C\to\mathbb R$，
$$
\int f(z)\,d\nu_{A_n}(z)-\int f(z)\,d\nu_{B_n}(z)\longrightarrow0
\quad\text{在 }L^1\text{ 中}.
\tag{81.3}
$$

**证明。** 先固定平面圆盘 $|z|\le K$，选择 $0<\varepsilon<1<R$。对 $\mu_{A_n,z},\mu_{B_n,z}$ 即两张移位矩阵的经验奇异值测度，(81.2) 的差界为 $(r_n/n)\log(R/\varepsilon)$。由第七十九章 (79.5)，各自去掉小奇异值处的截断时，期望绝对误差至多 $3\sqrt6\,\varepsilon(1+|\log\varepsilon|)$。对于大奇异值处，因
$$
\mathbb E\,n^{-1}\|A_n-zI\|_F^2=n^{-1}\|M_n-zI\|_F^2+1
\le 2n^{-1}\|M_n\|_F^2+2K^2+1,
$$
对应的二阶范数矩在 $|z|\le K$ 一致有界，$B_n$ 同理。对 $s>R\ge1$ 有 $\log s\le s^2/R$；故大奇异值截断误差的期望也有统一界 $C_K/R$，其中 $C_K$ 不依赖 $n,z$。三角不等式及 (80.4) 给
$$
\sup_{|z|\le K}\mathbb E|U_{A_n}(z)-U_{B_n}(z)|
\le \frac{r_n}n\log(R/\varepsilon)+6\sqrt6\,\varepsilon(1+|\log\varepsilon|)
+\frac{2C_K}{R}.
\tag{81.4}
$$
对每个固定 $z$，移位矩阵几乎必然可逆，因为它具有全维连续密度；可在各自的谱点为对数势指定任意有限值以进行期望差的可测定义，这不改变平面面积积分。先固定两截断再令 $n\to\infty$，最后令 $\varepsilon\downarrow0,R\uparrow\infty$，右端趋于零。

若 $f\in C_c^2(\mathbb C)$，其支撑包含在某圆盘 $|z|\le K$。应用 (80.3)、Tonelli 与 (81.4)，
$$
\mathbb E\left|\int f\,d(\nu_{A_n}-\nu_{B_n})\right|
\le \frac{\|\Delta f\|_{L^1(d^2z)}}{2\pi}
\sup_{|z|\le K}\mathbb E|U_{A_n}(z)-U_{B_n}(z)|\longrightarrow0.
$$
这里局部绝对可积性是确定性命题 80.2 的一部分，期望尾界又保证右侧的随机积分可处理。

最后扩展到一般有界连续 $f$。Schur 三角化给 $\sum_j|\lambda_j(A_n)|^2\le \|A_n\|_F^2$，所以 $\mathbb E\nu_{A_n}(\{|z|>K\})\le C_0/K^2$，$B_n$ 同理。给定 $\eta>0$，先取大 $K$ 控制盘外期望质量，再以连续紧支撑截断将 $f$ 变成在盘内与 $f$ 相同的紧支撑函数，最后用平面光滑紧支撑函数在闭盘及其外部对该紧支撑连续函数作一致逼近（如通过光滑卷积）。截断差的期望由盘外质量乘 $\|f\|_\infty$ 控制，逼近差由一致误差控制，光滑函数的积分差已由上段趋于零。令 $\eta\downarrow0$，得 (81.3)。证毕。

这是一条比较定理：例如如果 $\nu_{A_n}$ 已知依概率趋于某确定概率测度，那么 $\nu_{B_n}$ 对每个有界连续测试函数也有相同的极限。它没有单独构造该极限，也没有将高斯系数推至任意快趋零的情形；后一情形会改变第七十九章中的小球和对数尾常数，需要重新权衡秩误差与截断误差。

## 习题

[查看本章题解](SOLUTIONS.md#第八十一章)

<div data-mb-exercise="ch81-ex01">

**习题 81.1。** 对第一节的 $S_n,T_n$，写出二者的奇异值多重集与特征值多重集，直接核对 (81.1) 在这个例子中仍成立，而复谱经验测度迥异。

</div>

<div data-mb-exercise="ch81-ex02">

**习题 81.2。** 若两张 $n$ 阶矩阵的差秩为至多二，计算 $\varepsilon=1/n$、$R=n$（$n\ge2$）时 (81.2) 给出的截断对数差界，并给出其极限。

</div>

<div data-mb-exercise="ch81-ex03">

**习题 81.3。** 在定理 81.2 的条件中加强为 $r_n\le r_0$（常数）。取 $\varepsilon=n^{-1/2}$、$R=n^{1/2}$，由 (81.4) 给一个显式的紧圆盘对数势期待差上界。

</div>

<div data-mb-exercise="ch81-ex04">

**习题 81.4。** 对任意复矩阵 $A$，用 Schur 分解证明 $\sum_j |\lambda_j(A)|^2\le\|A\|_F^2$，再推导经验谱测度落在半径 $K$ 外的质量上界。

</div>

<div data-mb-exercise="ch81-ex05">

**习题 81.5。** 设 $M_n$ 为秩 $r_n=o(n)$ 的确定矩阵且 $\sup_n n^{-1}\|M_n\|_F^2<\infty$。结合第二十章的复 Ginibre 圆律与定理 81.2，说明 $M_n+G_n/\sqrt n$ 的经验谱为何仍依概率趋于均匀单位圆盘。

</div>
