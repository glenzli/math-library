# 第六十六章　新增格内容的任意固定偶阶矩：不用极限形状也能控制大跳步

Plancherel 增长中的新增格内容一般没有固定上界阶，因为某些极端杨图的角格内容可以和当前图的大小同阶。仅凭条件二、四阶矩足以控制内容和的平均波动，却还不足以直接刻画平方内容鞅的极限分布。这里回到角格的 Cauchy 变换，用边界差幂和的二阶差分公式，把任意高阶条件矩分解为若干关于旧格内容的和式，随后用 Hölder 与 Jensen 将不同阶的乘积归并到一个较低偶阶矩。在增长过程中逐阶归纳，可以证明每个固定 $2r$ 阶的新增内容矩至多是当前图大小的 $r$ 次方，无需假定已有极限形状。

## 66.1 条件矩的精确有限展开

记 $\lambda^{(n)}$ 为 Plancherel 增长的当前形状，$X_{n+1}$ 为下一格内容，$\mathcal F_n$ 为至该时刻的形状历史。记当前形状为 $\lambda$，$|\lambda|=n$。回顾[角格的 Cauchy 变换](64_young_content_transition_measure_and_corner_cauchy_transform.md)，若 $z^{-1}=t$，则形式级数
$$
 M_\lambda(t)=\sum_{d\ge0}\mathbb E[X_{n+1}^d\mid\lambda]t^d
            =\exp\left(\sum_{k\ge1}\frac{\Delta_k(\lambda)}k t^k\right),
$$
其中
$$
 \Delta_k(\lambda)=\sum_{c\in\lambda}
       [(c+1)^k-2c^k+(c-1)^k].
$$
这里对 $c\in\lambda$ 求和是指遍历所有格子的内容（可以重复），而非遍历不同内容。特别地，$\Delta_1=0$。定义 $m_d(\lambda)=\mathbb E[X_{n+1}^d\mid\lambda]$，取形式导数即可得到
$$
 d\,m_d(\lambda)=\sum_{k=2}^d\Delta_k(\lambda)m_{d-k}(\lambda),
 \qquad m_0=1 .
$$
这个递推确切恢复各阶条件矩。也可以直接展开指数，得到有限和
$$
 m_d(\lambda)=
 \sum_{\substack{q_2,\ldots,q_d\ge0\\
                  \sum_{k=2}^d k q_k=d}}
 \prod_{k=2}^d\frac{(\Delta_k(\lambda)/k)^{q_k}}{q_k!}.
$$
因此一个 $d$ 阶条件矩仅涉及有限个边界差幂和的乘积。虽然奇阶差幂和可能为负，取绝对值估计时仍可逐项处理。

## 66.2 单个边界差幂和的统一控制

令 $d\ge4$ 为固定偶整数，并设
$$
 B_d(\lambda)=n+\sum_{c\in\lambda}|c|^{d-2}.
$$
对 $2\le k\le d$，由二项式展开二阶差分，存在只依赖于 $k$ 的常数 $A_k$，使任意实数 $c$ 满足
$$
 |(c+1)^k-2c^k+(c-1)^k|
 \le A_k(1+|c|^{k-2}).
$$
这是因为最高的两项 $c^k,kc^{k-1}$ 均在二阶差分中消失，余下多项式次数至多 $k-2$。当 $k=2$ 时直接取常数界。

令 $\theta_k=(k-2)/(d-2)\in[0,1]$，对 $n\ge1$ 应用有限和的 Hölder 不等式（或凹函数 $x^{\theta_k}$ 的 Jensen 不等式），得到
$$
 \sum_{c\in\lambda}(1+|c|^{d-2})^{\theta_k}
 \le n^{1-\theta_k} B_d(\lambda)^{\theta_k}.
$$
并且 $1+|c|^{k-2}\le 2(1+|c|^{d-2})^{\theta_k}$，其中 $\theta_k=0$ 时直接用常数界。于是
$$
 |\Delta_k(\lambda)|
 \le 2A_k n^{1-\theta_k}B_d(\lambda)^{\theta_k}.
$$

对于指数展开的一项，若 $m=\sum_{k=2}^d q_k$ 是乘积中的因子总个数，记
$$
 \theta=\sum_{k=2}^d q_k\theta_k
        =\frac{d-2m}{d-2}.
$$
由于 $\sum kq_k=d$ 且每个 $k\ge2$，有 $1\le m\le d/2$，所以 $0\le\theta\le1$。上述单因子界相乘得到
$$
 \prod_{k=2}^d|\Delta_k(\lambda)|^{q_k}
 \le A_d' n^{m-\theta}B_d(\lambda)^\theta.
$$
常数 $A_d'$ 可以取仅依赖 $d$ 的值，因为固定 $d$ 的指数展开只有有限种因子数组。这项估计的关键是指数 $\theta$ 至多一：对随机杨图取期望时，使用 Jensen 即可把未知的高次随机乘积控制在 $B_d$ 的一次期望内。

## 66.3 逐偶阶归纳

**定理。** 对每个固定正整数 $r$，存在只依赖 $r$ 的常数 $C_r$，使得对于所有 $n\ge1$，Plancherel 增长的新增格内容满足
$$
 \mathbb E |X_{n+1}|^{2r}\le C_r n^r.
$$
时刻零的新增格内容为零。

**证明。** $r=1$ 时，条件二阶矩恒为 $n$，已证。设对 $r-1$ 已成立，其中 $r\ge2$，令 $d=2r$。在增长过程中，时刻 $n$ 的所有格子恰是前 $n$ 次加入的格子。因此
$$
 \mathbb E B_d(\lambda^{(n)})
 =n+\sum_{h=0}^{n-1}\mathbb E|X_{h+1}|^{2r-2}
 \le n+C_{r-1}\sum_{h=1}^{n-1}h^{r-1}
 \le C_r' n^r .
$$
这里没有将不同时间的内容当作独立变量，只使用期望的线性性。

对第66.1节的每项指数展开，乘积绝对值已被常数乘上 $n^{m-\theta}B_d(\lambda)^\theta$ 控制。由于 $0\le\theta\le1$，取期望并用 Jensen 得
$$
 \mathbb E n^{m-\theta}B_d^\theta
 \le n^{m-\theta}(\mathbb E B_d)^\theta
 \le C_r'' n^{m+(r-1)\theta}.
$$
代入 $\theta=(2r-2m)/(2r-2)$，幂指数恰好为
$$
 m+(r-1)\theta=m+(r-m)=r.
$$
因此固定偶数 $d=2r$ 的每个展开项期望绝对值都至多常数乘上 $n^r$，而展开项数、分母系数完全由 $d$ 决定，故 $\mathbb E m_{2r}(\lambda^{(n)})\le C_r n^r$。偶次幂非负，左端正是 $\mathbb E|X_{n+1}|^{2r}$。归纳完成。证毕。

这是对每个固定 $r$ 的渐近阶控制，常数一般依赖 $r$，没有证明一个可同时用于任意增长 $r=r(n)$ 的统一界，也不能据此直接断言最大行长的最优尾估计。在下一章，只需要 $r=2,3$ 已足够控制内容鞅和平方内容鞅的联合高斯极限。

## 习题

<div data-mb-exercise="ch66-ex01">

从 Cauchy 变换的对数级数求导，证明条件矩递推 $d\,m_d=\sum_{k=2}^d\Delta_k m_{d-k}$。用该递推恢复 $m_3$ 与 $m_4$ 的表达式。

</div>

<div data-mb-exercise="ch66-ex02">

展开六阶二阶差分 $(c+1)^6-2c^6+(c-1)^6$。写出 $\Delta_6$ 与当前内容平方和、四次幂和及格数之间的关系。

</div>

<div data-mb-exercise="ch66-ex03">

取 $d=6$，在指数展开中列出所有可能的因子类型 $\Delta_{k_1}\cdots\Delta_{k_m}$，并对各类核对 $m+(r-1)\theta=r$。

</div>

<div data-mb-exercise="ch66-ex04">

利用已经证明的 $\mathbb E X_{n+1}^2=n$、$\mathbb E X_{n+1}^4=O(n^2)$ 与 Cauchy–Schwarz，不借助更高阶矩直接证明 $\mathbb E|X_{n+1}|^3=O(n^{3/2})$。

</div>

<div data-mb-exercise="ch66-ex05">

固定 $\varepsilon>0$，利用四阶矩界证明
$\Pr(\max_{1\le k\le n}|X_k|>\varepsilon n)=O(n^{-1})$，其中常数可依赖 $\varepsilon$。说明该结论为何并不等价于控制最大新增内容在 $\sqrt n$ 尺度的紧性。

</div>
