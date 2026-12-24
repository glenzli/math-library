# 第三十二章　二项尾概率已经很小，正态还能算对它的倍数吗

做许多次同概率的重复试验，在均值附近看总次数，用正态刻度通常相当好。但若关心一个在均值右侧越移越远的门槛，即便绝对误差已经很小，报告的尾概率也可能是真值的几倍。二项分布有一条可以精算的捷径：先修改成功率，使原来的尾门槛变成新的中心，再把新旧概率的差精确折回去。这样既有指数项，也能算清以前容易漏掉的格点因子。

## 32.1 换成功率，使原来的右尾成为新的中心

取固定 $p\in(0,1)$、$q=1-p$，令 $K_n\sim\operatorname{Bin}(n,p)$。要估计 $\Pr_p(K_n\ge k)$，取整数 $np<k<n$，令 $u=k/n$，并写
$$
h=\log\frac{u q}{p(1-u)},\qquad
D(u\Vert p)=u\log\frac up+(1-u)\log\frac{1-u}{q}.
$$
这里 $h>0$，$D(u\Vert p)$ 是 Bernoulli 两参数间的相对熵。记 $\Pr_u$ 为成功率改成 $u$ 的二项律。对任一整数 $j$ 且 $0\le k+j\le n$，二项系数相消给出
$$
\Pr_p(K_n=k+j)=e^{-nD(u\Vert p)-hj}\Pr_u(K_n=k+j).
\tag{32.1}
$$
第一个因子记录改变中心的代价，第二个因子在原右尾里越往右惩罚越重。它是[第二十一章](21_exponential_tilting_for_sample_means.md)倾斜在二项模型中的准确形式，不是拟合一条缺少归一化常数的近似曲线。

## 32.2 尾和里的格点因子来自一个几何级数

**命题 32.1（二项中偏差尾的等价式）。** 若 $u_n=k_n/n\to p$ 且 $h_n\sqrt n\to\infty$，其中 $k_n>np$，则
$$
\Pr_p(K_n\ge k_n)\sim
\frac{e^{-nD(u_n\Vert p)}}{(1-e^{-h_n})\sqrt{2\pi n u_n(1-u_n)}} .
\tag{32.2}
$$

**证明。** 临时略去下标 $n$。在倾斜中心 $k=nu$ 附近，令
$$
r_j=\frac{\Pr_u(K_n=k+j)}{\Pr_u(K_n=k)}
=\prod_{\ell=1}^j\frac{1-(\ell-1)/(n-k)}{1+\ell/k},\qquad 0\le j\le n-k .
$$
每项均不超过一，故 $\sum_{j=0}^{n-k}e^{-hj}r_j\le(1-e^{-h})^{-1}$。为得匹配的下界，固定 $A>0$，只求和到 $\lfloor A/h\rfloor$。因 $k,n-k$ 都有 $n$ 量级，且 $h\sqrt n\to\infty$，这段内由 $\log(1+x)$ 与 $\log(1-x)$ 的局部界得 $|\log r_j|\le Cj^2/n=o(1)$ 一致成立。又有 $h\downarrow0$，所以这段的几何和乘 $(1-e^{-h})$ 趋到 $1-e^{-A}$。先取 $n$ 的极限再让 $A\to\infty$，得到总和与 $(1-e^{-h})^{-1}$ 等价。最后用 Stirling 算倾斜中心质量 $\Pr_u(K_n=k)\sim[2\pi n u(1-u)]^{-1/2}$，代入式 (32.1) 的尾和即得。$\square$

求和中典型的 $j$ 约为 $1/h$，比新的中心波动尺度 $\sqrt n$ 小，因而主要质量都来自倾斜中心的很近邻域。如果把和直接写成一个连续指数积分，会先得到 $1/h$；本命题保留 $1/(1-e^{-h})$，清楚显示格点求和究竟做了什么。本问题里 $h\to0$，两者才渐近相同。

## 32.3 正态尾的倍数误差由哪阶项首先出现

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
Mills 等价式也可直接用分部积分：对 $x>0$，$x\phi(x)/(1+x^2)\le\bar\Phi(x)\le\phi(x)/x$。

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

**证明。** 令 $\Delta=u_n-p=x_n\sqrt{pq/n}+O(n^{-1})$，后一项是取格点的误差。$D(p\Vert p)=D'(p\Vert p)=0$，对第一参数的二、三阶导数在 $p$ 处分别为 $1/(pq)$、$(2p-1)/(p^2q^2)$。对固定内点 $p$，四阶导数在其紧邻域有界，所以
$$
nD(u_n\Vert p)=\frac{x_n^2}{2}
+\frac{2p-1}{6\sqrt{pq}}\frac{x_n^3}{\sqrt n}
+O(x_n^4/n+x_n/\sqrt n),
$$
其中舍入带来的低阶修正已包含在最后一项。对 $x_n=O(n^{1/6})$ 余项趋零，代入式 (32.3) 得结果。若 $p=1/2$，关于 $\Delta$ 的展开是偶函数，四阶导数为 $32$，四次项为 $(4/3)\Delta^4$。代入 $\Delta=x_n/(2\sqrt n)+O(n^{-1})$ 得 $x_n^4/(12n)$；剩余 $O(x_n^6/n^2+x_n/\sqrt n)$ 对 $x_n=O(n^{1/4})$ 趋零。式 (32.3) 给对称情形。$\square$

## 32.4 小结：何时可以把绝对误差改读成倍数

非对称二项模型中，若 $1\ll x_n\ll n^{1/6}$，式 (32.4) 的比值趋一；高到 $x_n\sim c n^{1/6}$ 时，比值却趋于一个一般不等于一的常数。对称使三次偏差消失，才将窗口扩展到 $1\ll x_n\ll n^{1/4}$。耽误近似的不是取整了一个观测，而是指数里第一个没有消去的非二次项。固定阈值的常规中心极限、上一章的全轴绝对误差界、以及这里的特定右尾倍数，是三种不同的保证。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 不引用命题 32.1，直接从二项概率的比值推导式 (32.1)。在 $j=0$ 和 $j=1$ 各核对一次。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 从相邻二项质量的比值写出 $r_1$，并说明为什么把 $j$ 限到 $A/h$ 时能让所有 $r_j$ 一致趋一，而取 $j$ 在 $\sqrt n$ 尺度时同样的粗界不足以得到趋一。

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
