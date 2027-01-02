# 第三十二章　二项分布的中偏差与相对尾概率误差

二项分布在均值附近的分布函数可由中心极限定理近似，而当阈值逐渐远离均值时，即使尾概率的绝对误差趋零，相对误差仍未必趋零。本章通过指数倾斜使目标尾事件的边界成为倾斜分布的均值，再利用精确似然比及格点概率求和推导尾概率渐近等价式，并确定正态尾概率的相对误差适用尺度。

## 32.1 二项分布的指数倾斜

取固定 $p\in(0,1)$、$q=1-p$，令 $K_n\sim\operatorname{Bin}(n,p)$。要估计 $\Pr_p(K_n\ge k)$，取整数 $np<k<n$，令 $u=k/n$，并写
$$
h=\log\frac{u q}{p(1-u)},\qquad
D(u\Vert p)=u\log\frac up+(1-u)\log\frac{1-u}{q}.
$$
这里 $h>0$，$D(u\Vert p)$ 为参数不同的 Bernoulli 分布之间的相对熵。记 $\Pr_u$ 为成功概率为 $u$ 的二项分布下的概率。对任一整数 $j$ 且 $0\le k+j\le n$，二项系数相消给出
$$
\Pr_p(K_n=k+j)=e^{-nD(u\Vert p)-hj}\Pr_u(K_n=k+j).
\tag{32.1}
$$
第一个指数因子由原分布与倾斜分布的相对熵决定，第二个指数因子随距倾斜均值的格点位移增大而减小。式 (32.1) 是[第二十一章](21_exponential_tilting_for_sample_means.md)指数倾斜在二项分布中的精确似然比恒等式。

## 32.2 中偏差尾概率的格点修正

**命题 32.1（二项中偏差尾的等价式）。** 若 $u_n=k_n/n\to p$ 且 $h_n\sqrt n\to\infty$，其中 $k_n>np$，则
$$
\Pr_p(K_n\ge k_n)\sim
\frac{e^{-nD(u_n\Vert p)}}{(1-e^{-h_n})\sqrt{2\pi n u_n(1-u_n)}} .
\tag{32.2}
$$

**证明。** 证明中暂略下标 $n$。在倾斜中心 $k=nu$ 附近，令
$$
r_j=\frac{\Pr_u(K_n=k+j)}{\Pr_u(K_n=k)}
=\prod_{\ell=1}^j\frac{1-(\ell-1)/(n-k)}{1+\ell/k},\qquad 0\le j\le n-k .
$$
每项均不超过一，故 $\sum_{j=0}^{n-k}e^{-hj}r_j\le(1-e^{-h})^{-1}$。为得匹配的下界，固定 $A>0$，只求和到 $\lfloor A/h\rfloor$。因 $k,n-k$ 都有 $n$ 量级，且 $h\sqrt n\to\infty$，这段内由 $\log(1+x)$ 与 $\log(1-x)$ 的局部界得 $|\log r_j|\le Cj^2/n=o(1)$ 一致成立。又有 $h\downarrow0$，所以这段的几何和乘 $(1-e^{-h})$ 趋到 $1-e^{-A}$。先取 $n$ 的极限再让 $A\to\infty$，得到总和与 $(1-e^{-h})^{-1}$ 等价。最后用 Stirling 算倾斜中心质量 $\Pr_u(K_n=k)\sim[2\pi n u(1-u)]^{-1/2}$，代入式 (32.1) 的尾和即得。$\square$

尾和的主要贡献来自 $j$ 为 $1/h$ 量级的区域，该尺度小于倾斜分布的中心波动尺度 $\sqrt n$。以连续指数积分近似离散尾和时得到 $1/h$，而本命题保留精确格点几何和对应的因子 $1/(1-e^{-h})$。本问题中 $h\to0$，故两者渐近等价。

## 32.3 正态尾概率的相对误差窗口

写
$$
Z_n=\frac{K_n-np}{\sqrt{npq}},\qquad
k_n=\lceil np+x_n\sqrt{npq}\rceil,\qquad x_n>0.
$$
若 $x_n\to\infty$ 且 $x_n=o(\sqrt n)$，则 $u_n\to p$、$h_n\sim(u_n-p)/(pq)$，从而 $h_n\sqrt{n u_n(1-u_n)}\sim x_n$。利用式 (32.2)、$1-e^{-h_n}\sim h_n$ 与正态 Mills 等价式 $\bar\Phi(x)\sim\phi(x)/x$，得到
$$
\frac{\Pr(Z_n\ge x_n)}{\bar\Phi(x_n)}
=\exp\!\left(\frac{x_n^2}{2}-nD(u_n\Vert p)+o(1)\right).
\tag{32.3}
$$
由分部积分亦可直接导出 Mills 等价式：对 $x>0$，$x\phi(x)/(1+x^2)\le\bar\Phi(x)\le\phi(x)/x$。

**定理 32.2（两种相对误差窗口）。** 若 $p\ne1/2$、$x_n\to\infty$ 且 $x_n=O(n^{1/6})$，则
$$
\frac{\Pr(Z_n\ge x_n)}{\bar\Phi(x_n)}
=\exp\!\left(\frac{1-2p}{6\sqrt{pq}}\frac{x_n^3}{\sqrt n}+o(1)\right).
\tag{32.4}
$$
若 $p=1/2$、$x_n\to\infty$ 且 $x_n=O(n^{1/4})$，则
$$
\frac{\Pr(Z_n\ge x_n)}{\bar\Phi(x_n)}
=\exp\!\left(-\frac{x_n^4}{12n}+o(1)\right).
\tag{32.5}
$$

**证明。** 令 $\Delta=u_n-p=x_n\sqrt{pq/n}+O(n^{-1})$，余项为格点舍入误差。$D(p\Vert p)=D'(p\Vert p)=0$，对第一参数的二、三阶导数在 $p$ 处分别为 $1/(pq)$、$(2p-1)/(p^2q^2)$。对固定内点 $p$，四阶导数在其紧邻域有界，所以
$$
nD(u_n\Vert p)=\frac{x_n^2}{2}
+\frac{2p-1}{6\sqrt{pq}}\frac{x_n^3}{\sqrt n}
+O(x_n^4/n+x_n/\sqrt n),
$$
其中格点舍入所产生的低阶项已计入余项。对 $x_n=O(n^{1/6})$ 余项趋零，代入式 (32.3) 得结果。若 $p=1/2$，关于 $\Delta$ 的展开是偶函数，四阶导数为 $32$，四次项为 $(4/3)\Delta^4$。代入 $\Delta=x_n/(2\sqrt n)+O(n^{-1})$ 得 $x_n^4/(12n)$；剩余 $O(x_n^6/n^2+x_n/\sqrt n)$ 对 $x_n=O(n^{1/4})$ 趋零。式 (32.3) 给对称情形。$\square$

## 32.4 绝对误差与相对误差

在非对称二项模型中，当 $1\ll x_n\ll n^{1/6}$ 时，式 (32.4) 的比值趋于一；当 $x_n\sim c n^{1/6}$ 时，该比值一般趋于不同于一的常数。对称情形下三阶项消失，故适用范围扩展至 $1\ll x_n\ll n^{1/4}$。限制相对误差近似范围的是速率函数展开中首个非零非二次项，而非格点舍入本身。固定阈值的中心极限、全轴的一致绝对误差界及随样本量增长的右尾阈值的相对误差等价式，分别对应不同的近似结论。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 不引用命题 32.1，直接从二项概率的比值推导式 (32.1)。分别验证 $j=0$ 和 $j=1$ 时的恒等式。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 从相邻二项质量的比值写出 $r_1$，并说明为何将 $j$ 限制在 $A/h$ 以下能保证所有 $r_j$ 一致趋于一，而 $j$ 为 $\sqrt n$ 量级时该估计不足以得到此结论。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 取 $p=1/4$，$x_n\sim c n^{1/6}$，$c>0$。求实际二项右尾和正态右尾的极限比值，并判断哪一方较大。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 当 $p=1/2$，分别在 $x_n=n^{1/5}$ 与 $x_n=c n^{1/4}$ 两个尺度给出式 (32.5) 的比值极限。为什么两种情形的绝对误差都可趋零而相对误差不一样？

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 满足命题 32.1 时，求边界单个质量 $\Pr_p(K_n=k_n)$ 相对于整个右尾的比值等价式。将事件 $K_n\ge k_n$ 改为 $K_n>k_n$，两者概率的比值趋多少？

</div>
