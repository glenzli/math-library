# 第八十章 素数秩一格点的分数幂选择与随机化比较

随机整体平移只能去掉不同对偶频率之间的交叉项，不能保证低阶频率不落入对偶集合。生成向量的选择因而成为独立的近似问题。本章在素数节点数下利用有限域中的线性方程计数，先推导随机生成向量的精确误差，再通过分数幂估计证明存在优于均匀随机选择的固定向量，使混合光滑函数的确定性误差几乎达到一维的光滑度指数。重点在于区分随机平均、最坏均方和经过选择的规则，而不是把三种界混在一起。

## 80.1 有限域碰撞概率

取素数 $p$，从 $\mathbb F_p^d\setminus\{0\}$ 中均匀取 $Z$，把其分量提升为整数代表。所有这样的向量都使格点有 $p$ 个不同节点。对于固定非零整频率 $k$，有

$$
\pi_p(k)=\mathbb P(k\cdot Z=0\bmod p)=
\begin{cases}
1,&k\in p\mathbb Z^d,\\
q_{p,d}:=(p^{d-1}-1)/(p^d-1),&k\notin p\mathbb Z^d.
\end{cases}
$$

这是因为后一种情况的线性泛函在有限域上非零，其核具有 $p^{d-1}$ 个元素，除去零向量后就是分子。注意 $q_{p,d}<1/p$；当 $d=1$ 时恰为零。

记 $s_*=\min_j s_j$。在独立均匀随机平移下，对固定输入 $f$，由前章公式与 Tonelli 定理，

$$
\mathbb E_{Z,\Theta}|Q_{p,Z,\Theta}(f)-I(f)|^2
=\sum_{k\ne0}\pi_p(k)|\widehat f(k)|^2.
$$

因此全 Hilbert 单位球上的均方最坏平方误差恰为

$$
\max\{q_{p,d},p^{-2s_*}\}.
$$

第一项由任一单位坐标频率达到（其权重为一且不全被 $p$ 整除），第二项由 $p e_j$ 且 $s_j=s_*$ 达到。对于 $d\ge2$，随素数 $p$ 增长，$q_{p,d}\sim p^{-1}$，而 $2s_*>1$，故随机选择生成向量和随机平移的最坏均方根为 $p^{-1/2}(1+o(1))$。一维无此退化，误差恰为 $p^{-s_*}$。这不是声称更好的固定生成向量不存在；最坏输入在随机生成过程中偶尔碰撞低频，足以产生这个误差。

## 80.2 分数幂与确定性好向量存在

定义 $E(Z)=E_{\rm det}(p,Z)$，给定 $1/(2s_*)<\lambda\le1$。对非负实数和，$(\sum a_i)^\lambda\le\sum a_i^\lambda$，有限和由二项次可加性证明，无穷和用单调极限。故

$$
E(z)^{2\lambda}\le
\sum_{k\in L^\perp_{p,z}\setminus\{0\}}w(k)^{-\lambda}.
$$

令 $A_j=2\zeta(2s_j\lambda)$，$S_\lambda=\prod_j(1+A_j)-1<\infty$。全非零整数频率的 $w^{-\lambda}$ 总和就是 $S_\lambda$；全被 $p$ 整除的非零频率总和为

$$
T_{p,\lambda}=\prod_j[1+A_jp^{-2s_j\lambda}]-1
\le p^{-2s_*\lambda}S_\lambda.
$$

最后的不等式逐个展开乘积非空项即可，因为每个非空子集总指数至少 $2s_*\lambda$。取期望后由碰撞概率得到

$$
\begin{aligned}
\mathbb E E(Z)^{2\lambda}
&\le T_{p,\lambda}+q_{p,d}(S_\lambda-T_{p,\lambda})\\
&\le S_\lambda(p^{-2s_*\lambda}+p^{-1})
\le 2S_\lambda p^{-1}.
\end{aligned}
$$

有限样本空间中至少存在一个非零生成向量 $z_p$，其误差的 $2\lambda$ 次方不超过平均值。因此

$$
E_{\rm det}(p,z_p)\le (2S_\lambda)^{1/(2\lambda)}p^{-1/(2\lambda)}.
$$

对任意 $\varepsilon>0$，可选上述 $\lambda$ 使 $1/(2\lambda)>s_*-\varepsilon$，从而存在固定生成向量达到 $O(p^{-s_*+\varepsilon})$。另一方面 $pe_j\in L^\perp$，其逆权重为 $p^{-2s_j}$，故任意 $z$ 的确定性误差至少 $p^{-s_*}$，随机平移最坏均方根也至少该值。存在性界的幂指数可任意接近这一障碍；这里只是固定维度的幂指数结论，不能将 $S_\lambda$ 随维数和接近临界 $\lambda$ 的增长忽略。

## 80.3 选择、抽检与误差证书

上述证明也可给出选取随机候选的概率保证。任取 $0<\eta<1$，Markov 不等式给

$$
\mathbb P_Z\left(E(Z)>
\left(\frac{2S_\lambda}{\eta p}\right)^{1/(2\lambda)}\right)\le\eta.
$$

若独立产生 $R$ 个非零生成向量，全部大于阈值的概率至多 $\eta^R$。选择低误差向量需要实际计算或严格界定误差；只产生很多候选却不判断哪一个更好，并不会自动获得该选取后的确定性误差保证。若计算双格点和时截断到 $\|k\|_\infty\le K$，可用所有被截掉频率的 $w^{-1}$ 总和控制尾部，

$$
\sum_{\|k\|_\infty>K}w(k)^{-1}
\le\sum_{j=1}^d
\frac{2K^{1-2s_j}}{2s_j-1}
\prod_{i\ne j}(1+2\zeta(2s_i)),\qquad K\ge1\text{ 为整数}.
$$

这是坐标并集上界和积分测试的直接应用，可得到不依赖候选向量的严格加法误差区间。它并不提供高维生成向量搜索的快速实现；更有效的分量构造需要额外算法分析。

## 80.4 习题

<div data-mb-exercise="ch80-ex01">

计算 $p=5,d=2$ 时随机非零生成向量的低频碰撞概率，并对 $s_1=s_2=1$ 求随机生成加随机平移的最坏均方根。

</div>

<div data-mb-exercise="ch80-ex02">

严格证明在 $\lambda\in(0,1]$ 时非负项无穷和的分数幂不等式，并证明乘积尾项估计 $T_{p,\lambda}\le p^{-2s_*\lambda}S_\lambda$。

</div>

<div data-mb-exercise="ch80-ex03">

对于 $s_*=2$ 的情况，给定 $\varepsilon=1/4$，选一个合法的 $\lambda$ 使存在性界指数大于 $7/4$；写明所得到的显式常数。

</div>

<div data-mb-exercise="ch80-ex04">

对 $p=7,d=2$，比较 $z=(1,0)$ 与 $z=(1,2)$ 的最坏随机平移均方根，假设 $s_1=s_2=1$。用最小对偶权重精确求值。

</div>

<div data-mb-exercise="ch80-ex05">

证明截断双格点和得到的误差平方上下界。若两个候选的截断误差平方之差大于共同尾界，证明可严格判断二者的真实误差大小。

</div>

[本章习题解答](SOLUTIONS.md#第八十章)
