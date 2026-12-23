# 第十四章　GOE 的一个方向，为什么也看见半圆

把一张噪声矩阵沿同一个探针方向读很多遍，读到的不是普通特征值直方图：距探针近的特征向量贡献大，几乎垂直的向量贡献小。第三章已经说明，一个正的秩一信号能否把最大特征值推出半圆，真正需要的是这个**方向**看到的谱。现在把噪声取成 GOE，并把探针固定为单位向量。我们先算随机方向如何给特征值分配权重，再证明这些加权读数几乎必然回到半圆。这一步不能只靠经验谱分布：同一组特征值，换一个探针就可能读出另一条曲线。

## 14.1　固定方向与随机方向的交换

沿用[第八章](08_goe_extreme_eigenvalues_and_gaussian_comparison.md)的归一化，$H_n$ 的非对角上三角元素独立服从 $\mathcal N(0,1/n)$，对角独立服从 $\mathcal N(0,2/n)$，其余由对称性给出。记经验谱分布为 $\mu_n$。对确定单位向量 $u_n$，取任意标准正交特征基 $q_1,\ldots,q_n$，沿用[第三章](03_rank_one_perturbations_and_outliers.md)的方向谱测度
$$
\nu_n=\sum_{i=1}^n|\langle u_n,q_i\rangle|^2\,\delta_{\lambda_i(H_n)}.
$$
重根处将同一特征值的权重相加，因而这个测度不依赖特征基选择。对有界 Borel 函数 $f$，有 $\int f\,d\nu_n=u_n^\mathsf T f(H_n)u_n$，而 $\int f\,d\mu_n=n^{-1}\operatorname{tr}f(H_n)$。

**引理 14.1（方向随机化而不改变谱）。** 对任意确定的单位向量 $u$，若 $V$ 是独立于 $H_n$ 的均匀球面向量，则
$$
\left(u^\mathsf T f(H_n)u,\ \operatorname{tr}f(H_n)\right)
\ \overset{d}{=}\
\left(V^\mathsf T f(H_n)V,\ \operatorname{tr}f(H_n)\right).
$$

**证明。** $H_n$ 在实对称矩阵空间上的密度与 $\exp[-n\operatorname{tr}(H_n^2)/4]$ 成正比。共轭 $H\mapsto Q^\mathsf T H Q$ 保持 Frobenius 内积，因而保持体积和密度，对每个正交矩阵 $Q$ 都不改变分布。固定任意单位方向 $v$，选一个 $Qu=v$ 的正交矩阵。于是 $v^\mathsf T f(H)v=u^\mathsf T f(Q^\mathsf T H Q)u$，同时 $\operatorname{tr}f(H)=\operatorname{tr}f(Q^\mathsf T H Q)$。最后对与 $H_n$ 独立的 $v=V$ 积分。这里不需要另行假设某个排序或定符号方式下的特征向量相互独立。

## 14.2　一份特征值列表，如何随机分配权重

**引理 14.2（球面加权平均的方差与尾界）。** 若 $V$ 均匀分布在 $\mathbb R^n$ 的单位球面上，$n\ge2$，给定实数 $a_1,\ldots,a_n$，记 $\bar a=n^{-1}\sum_i a_i$，则
$$
\mathbb E\sum_i a_iV_i^2=\bar a,\qquad
\operatorname{Var}\!\left(\sum_i a_iV_i^2\right)
=\frac{2}{n+2}\left(\frac1n\sum_i a_i^2-\bar a^{\,2}\right).
\tag{14.1}
$$
若 $\max_i|a_i|\le M$，则对每个 $\varepsilon>0$ 有
$$
\mathbb P\!\left(\left|\sum_i a_iV_i^2-\bar a\right|>\varepsilon\right)
\le \frac{576+960\,M^4/\varepsilon^4}{n^2}.
\tag{14.2}
$$

**证明。** 对称性给出 $\mathbb EV_i^2=1/n$。写 $a_\star=\mathbb EV_1^4$、$b_\star=\mathbb EV_1^2V_2^2$。把第一坐标旋转为 $(V_1+V_2)/\sqrt2$，反射对称性消去奇数项，得 $a_\star=(a_\star+3b_\star)/2$，即 $a_\star=3b_\star$。由 $(\sum V_i^2)^2=1$ 得 $na_\star+n(n-1)b_\star=1$，因而 $a_\star=3/[n(n+2)]$、$b_\star=1/[n(n+2)]$。展开加权和的平方就得 (14.1)。

要得到关于 $n$ 可求和的尾界，取独立标准高斯 $g_i$，设 $R=\sum_i g_i^2$，以 $V_i=g_i/\sqrt R$ 实现球面分布。记 $b_i=a_i-\bar a$、$T=\sum_i b_i(g_i^2-1)$，则加权平均与 $\bar a$ 之差为 $T/R$。对任意系数 $c_i$，用 $\mathbb E(g_i^2-1)^2=2$、$\mathbb E(g_i^2-1)^4=60$、独立和中心化，有
$$
\mathbb E\left(\sum_i c_i(g_i^2-1)\right)^4
=48\sum_i c_i^4+12\left(\sum_i c_i^2\right)^2.
$$
取 $c_i=1$ 得 $\mathbb E(R-n)^4=12n^2+48n$。用四阶矩控制分母，$\mathbb P(R<n/2)\le 192/n^2+768/n^3\le 576/n^2$。再用 $\sum_i b_i^2=\sum_i a_i^2-n\bar a^2\le nM^2$，得 $\mathbb ET^4\le60n^2 M^4$。在 $R\ge n/2$ 时，$|T/R|>\varepsilon$ 意味着 $|T|>n\varepsilon/2$；它的概率至多 $960M^4/(n^2\varepsilon^4)$。两部分相加得 (14.2)。

**例 14.3（三个谱点的一次读数）。** 若固定谱为 $1,2,4$，平均读数为 $7/3$，但沿随机方向读一次并不会恰等于 $7/3$。由 (14.1) 其方差为 $\frac25(7-49/9)=28/45$。若把同一组三个小数换成一个共同值，方差才等于零。随机方向集中的是有界权重平均，不是每个单独权重都恰为 $1/n$。

## 14.3　把方向谱送进外点定理

**定理 14.4（GOE 的方向半圆律）。** 令所有 $H_n$ 定义在同一概率空间上，不要求不同阶独立。对任意确定的单位向量列 $u_n$，几乎必然有
$$
\nu_n\ \Rightarrow\ \mu_{\rm sc}.
$$
固定紧区间 $K=[a,b]\subset(2,\infty)$，令 $G_n(z)=u_n^\mathsf T(zI-H_n)^{-1}u_n$。对几乎每条样本路径，充分大的 $n$ 时 $K$ 全部位于谱的右侧，并且在 $K$ 上一致有
$$
G_n(z)\longrightarrow m(z),\qquad
u_n^\mathsf T(zI-H_n)^{-2}u_n\longrightarrow -m'(z),
\quad m(z)=\frac{z-\sqrt{z^2-4}}2.
\tag{14.3}
$$

**证明。** 先固定一个有界连续函数 $f$。由引理 14.1，可保持同一组特征值而换成独立的球面向量。对 $H_n$ 条件化，在其特征基中球面向量仍均匀，应用 (14.2) 的上界，取 $a_i=f(\lambda_i)$、$M=\|f\|_\infty$。界不依赖条件化后的矩阵，故对真实的 $\int f\,d\nu_n-\int f\,d\mu_n$ 也成立。对每个正有理 $\varepsilon$ 用 Borel–Cantelli，差几乎必然趋零。

在一个概率一事件上，可以同时取 $f_j(t)=[\max(-3,\min(t,3))]^j$，$j=0,1,\ldots$。由第八章定理 8.4，充分大的 $n$ 有 $\|H_n\|_{\rm op}\le3$；由第二章的半圆律，经验分布在这些测试上的积分趋于半圆积分。因而在同一个概率一事件上，$\nu_n$ 对每个多项式的积分都趋于半圆积分。对任意连续函数在 $[-3,3]$ 上作一致多项式逼近，即得弱收敛。

令 $\delta=(a-2)/2$。充分大的 $n$ 时 $\lambda_{\max}(H_n)\le 2+\delta$。对固定 $z\in K$，使用有界连续函数 $t\mapsto(z-\min(t,2+\delta))^{-j}$，$j=1,2$，即可取极限；半圆的解析式用第三章引理 3.5。对 $z\in K$，这两类积分的导数绝对值至多 $j\delta^{-j-1}$，半圆的两个极限函数也满足同一界。用 $K$ 的有限网格控制上确界，从固定点收敛得到 (14.3)。

**推论 14.5（一个固定尖峰的顶点）。** 取 $\theta>0$，令 $B_n(\theta)=H_n+\theta u_nu_n^\mathsf T$。则
$$
\lambda_{\max}(B_n(\theta))\longrightarrow L(\theta):=
\begin{cases}
2,&0<\theta\le1,\\
\theta+\theta^{-1},&\theta>1
\end{cases}
\quad\text{几乎必然}.
\tag{14.4}
$$
有限阶时几乎必然有 $\lambda_{\max}(B_n(\theta))>\lambda_{\max}(H_n)$，但第二大的特征值不超过 $\lambda_{\max}(H_n)$（$n\ge2$）。

**证明。** 定理 14.4 和第八章定理 8.4 验证了第三章定理 3.6 两条确定性前提，直接得 (14.4)。有限阶方面，利用引理 14.1 中同一不变性论证，将 $u_n$ 对最大特征空间的投影问题换成独立球面向量。它落入该非零子空间的正交补的概率为零。令 $z$ 从右趋于 $\lambda_{\max}(H_n)$，该空间非零的权重使 $G_n(z)\to+\infty$，而 $z\to+\infty$ 时 $G_n(z)\to0$。由第三章命题 3.3，$\theta G_n(z)=1$ 有唯一根，给出严格推出的顶点。对第二大值使用极小极大公式，选 $u_n^\perp$ 这一个余维一子空间；扰动在该空间的二次型为零，故第二大值至多是 $\lambda_{\max}(H_n)$。

固定探针的假设很重要。若观测噪声后直接选其最大特征向量作 $u_n$，方向谱是单个原子 $\delta_{\lambda_{\max}(H_n)}$，顶点就是 $\lambda_{\max}(H_n)+\theta$；阈值 $1$ 不再适用。[下一章](15_spike_alignment_and_spectral_shrinkage.md)继续区分「顶点是否离开谱边」与「顶端特征向量是否对准信号」。

一般低秩结论见 [Benaych-Georges 与 Nadakuditi（2011）](https://doi.org/10.1016/j.aim.2011.02.007)；本章的 GOE 固定方向证明不依赖其一般定理。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 取相同的确定矩阵 $H=\operatorname{diag}(2,0)$，分别以 $u=e_1$ 和 $u=e_2$ 加入强度 $\theta=1$ 的正尖峰。求方向谱和新顶点。哪一种没有在原谱边右侧产生根？

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 若 $V$ 是 $n$ 维均匀球面向量，$1\le k<n$，求 $\sum_{i=1}^k V_i^2$ 的均值和方差。设 $k/n\to p$，说明它是否收敛及收敛到哪里。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 对 GOE 固定方向模型，分别取 $\theta=1/2,1,2,3$，求新顶点的极限。把 $\theta+\theta^{-1}$ 无条件代入时，哪一个例子给出错误的顶点？

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 设 $P$ 是实对称的半正定矩阵且 $\operatorname{rank}P=r<n$。证明 $\lambda_{r+1}(H+P)\le \lambda_{\max}(H)$。给一个恰有 $r$ 个特征值超过原谱边的例子。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 已知 $\|H\|_{\rm op}\le2.1$、$\|u\|_2=1$。对 $z=3$、$w=3.05$，不逐个计算特征值，分别给出方向的一次、二次逆矩阵读数之差的绝对值上界。

</div>
