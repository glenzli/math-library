# 第九章　把全部特征值加起来，波动有多大

最大特征值只看最极端的一点。另一类问题把所有特征值变成同一种读数再相加，例如总和反映矩阵的迹，平方和反映总能量。与谱边相比，这些读数更接近全局平均，却不一定有同样的误差尺度。本章先把两个可完全计算的量做精确，再证明一般 Lipschitz 谱平均的波动上界。

## 9.1　两种谱迹，一条可剥离的共同方向

沿用定义 8.1，记 $N=n(n+1)/2$ 为独立高斯坐标数。令
$$
T_n=\operatorname{tr}H_n=\sum_i\lambda_i(H_n),\qquad
S_n=\operatorname{tr}(H_n^2)=\sum_i\lambda_i(H_n)^2.
$$
由对称性 $\operatorname{tr}(H_n^2)=\sum_{ij}H_{ij}^2$，每个非对角坐标出现两次。故
$$
T_n=\sqrt{\frac2n}\sum_i Z_{ii},\qquad
S_n=\frac2n\sum_{i\le j}Z_{ij}^2.
\tag{9.1}
$$

**命题 9.1（精确分布及依赖）。** $T_n\sim\mathcal N(0,2)$，$S_n\sim(2/n)\chi^2_N$，且可写成
$$
S_n=\frac{T_n^2}{n}+R_n,\qquad
R_n\sim(2/n)\chi^2_{N-1},\quad R_n\text{ 与 }T_n\text{ 独立}.
\tag{9.2}
$$
当 $N=1$ 时，将自由度零的卡方理解为恒零。特别地 $\mathbb E S_n=n+1$、$\operatorname{Var}(S_n)=4+4/n$；$T_n,S_n$ 不独立，即使二者协方差为零。

**证明。** 只需把 $Z=(Z_{ij})_{i\le j}$ 作正交变换，使第一根坐标轴是对角线上每个位置取 $1/\sqrt n$、其他位置取零的单位向量。则第一坐标为 $T_n/\sqrt2$，其余 $N-1$ 个标准高斯独立于它；平方范数保留，代入 (9.1) 得 (9.2)。卡方和的矩给期望及方差。因 $T_n$ 关于零对称且 $R_n$ 独立，$\operatorname{Cov}(T_n,S_n)=0$；但 $\operatorname{Cov}(T_n^2,S_n)=\operatorname{Var}(T_n^2)/n=8/n>0$，故不独立。

**定理 9.2（低阶谱迹的联合极限）。** 当 $n\to\infty$，$(T_n,S_n-(n+1))$ 依分布趋于两个独立的高斯变量，均值均为零、方差依次为 $2,4$。

**证明。** $R_n-\mathbb E R_n$ 的分布是 $2/n$ 乘以 $N-1$ 个独立的 $Z^2-1$ 之和；由于单项方差为二，中心极限定理和 $2\sqrt{2(N-1)}/n\to2$ 给极限 $\mathcal N(0,4)$。对每个 $n$，$T_n$ 与 $R_n$ 独立，所以联合特征函数等于两个边际特征函数的乘积，给出独立极限。最后 $(T_n^2-2)/n$ 的均方为 $8/n^2$，趋于零；用 (9.2) 及 Slutsky 定理便能换回 $S_n-(n+1)$。

**例题 9.3（中心差一个常数，比波动还重要）。** 对经验谱二阶矩 $S_n/n$，半圆律给大尺度中心 $1$；但在放大 $n$ 倍后，它的中心不是零：$n(S_n/n-1)=S_n-n$ 趋于 $\mathcal N(1,4)$。若先减去精确均值 $1+1/n$，同倍数放大后才得到 $\mathcal N(0,4)$。以极限值中心化是否够用，要拿偏差跟波动尺度比较。

## 9.2　一般谱平均：先量出特征值一起动了多少

把实对称矩阵的特征值一律按从大到小排列。

**引理 9.4（平方谱位移上界）。** 对实对称 $A,B$，
$$
\sum_{i=1}^n[\lambda_i(A)-\lambda_i(B)]^2\le\|A-B\|_F^2.
\tag{9.3}
$$

**证明。** 设有序特征值分别为 $a_i,b_j$，相应正交特征基分别为 $u_i,v_j$。令 $p_{ij}=|\langle u_i,v_j\rangle|^2$，则每行每列之和均为一，而且 $\operatorname{tr}(AB)=\sum_i a_i c_i$，其中 $c_i=\sum_jp_{ij}b_j$。对任意 $k<n$，$\sum_{i\le k}c_i=\sum_jq_j b_j$，$q_j=\sum_{i\le k}p_{ij}\in[0,1]$ 且 $\sum_jq_j=k$。因 $b_j$ 递减，将阈值 $b_k$ 减去后可直接比较：
$$
\sum_jq_j(b_j-b_k)\le\sum_{j\le k}(b_j-b_k).
$$
所以 $\sum_{i\le k}c_i\le\sum_{i\le k}b_i$，两者的总和在 $k=n$ 相同。用分部求和把 $\sum_i a_i c_i$ 写成 $a_n\sum_i c_i+\sum_{k<n}(a_k-a_{k+1})\sum_{i\le k}c_i$，得到 $\operatorname{tr}(AB)\le\sum_i a_i b_i$。将两边代入 Frobenius 平方展开 $\|A-B\|_F^2=\sum_i a_i^2+\sum_i b_i^2-2\operatorname{tr}(AB)$ 即得。

**定理 9.5（Lipschitz 谱平均的集中）。** 若 $\varphi:\mathbb R\to\mathbb R$ 满足 $|\varphi(x)-\varphi(y)|\le L|x-y|$，令 $F_n=n^{-1}\sum_i\varphi(\lambda_i(H_n))$。对 $L>0,\ t>0$，
$$
\mathbb P(|F_n-\mathbb E F_n|>t)\le 2\exp\left(-\frac{n^2 t^2}{4L^2}\right).
\tag{9.4}
$$
若 $L=0$，$F_n$ 恒定。

**证明。** 比较两张矩阵，对有序特征值逐项应用 Lipschitz 性，再用 Cauchy–Schwarz 与引理 9.4，得到
$$
\left|\frac1n\sum_i\varphi(\lambda_i(A))-\frac1n\sum_i\varphi(\lambda_i(B))\right|
\le\frac{L}{\sqrt n}\left(\sum_i|\lambda_i(A)-\lambda_i(B)|^2\right)^{1/2}
\le\frac{L}{\sqrt n}\|A-B\|_F .
$$
按第八章的归一化，换成独立标准高斯坐标之后 Lipschitz 常数至多 $\sqrt2 L/n$。代入高斯集中即得 (9.4)。

与最大特征值只依赖一个方向不同，这个谱平均对所有有序位移取均值，得到额外 $n^{-1/2}$ 因子。这是围绕**精确期望**的波动界，不给 $\mathbb EF_n$ 接近半圆积分的速率，也不保证误差必有非退化正态极限。$\varphi(x)=x^2$ 并非全局 Lipschitz；它的精确波动来自 9.1 的直接计算，而非把 $L$ 任意换成有限常数。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 对 $n=3$，求 $T_n,S_n,R_n$ 各自的精确边际分布，并计算 $\mathbb E S_n$、$\operatorname{Var}(S_n)$ 与 $\mathbb E(S_n\mid T_n)$。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 对固定实数 $a,b$，给出 $aT_n+b(S_n-(n+1))$ 的极限分布。如果将 $n+1$ 改成 $n$，极限会怎样改变？

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 取 $A=\operatorname{diag}(4,1)$、$B=\operatorname{diag}(0,2)$。用两边各自计算验证 (9.3)，并举一个同为对角矩阵但 (9.3) 取等号的排列。为什么不能直接按对角位置去匹配有序特征值？

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 对固定 $r>0$，令 $\varphi_r(x)=\min(|x|,r)$，推导其谱平均以至少 $1-\delta$ 的概率落在距精确均值多远的区间。再说明该结论不能给出同半圆积分比较的偏差界。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 对 $\varphi(x)=x$，把 (9.4) 得到的尾界与利用 $T_n$ 精确正态分布求出的尾概率对照。对 $\varphi(x)=x^2$，解释为何不能用同样的 Lipschitz 论证、但可算出同量级的标准差。

</div>
