# 第一百六十三章　截断 Haar 谱圆周的外侧点数、临界环带与高斯波动

第 159 章的最大模 Gumbel 中心在宏观边缘之外约 $\sqrt{\log n}$ 个微观标准差；上一章的局部边缘核则说明在边缘本身强度是内区的一半。但整条圆周外侧一共有多少根，计数是否趋于泊松，不能从最大根或一个局部窗口的结论直接得到。本章回到独立 Beta 半径，严格控制各形状在径向边缘的非同分布概率，给出圆周外侧点数的均值、方差和中心极限。

## 163.1　边缘阈值下各形状的标准化

设 $M=M_n\ge n$、$M/n\to\gamma\in[1,\infty)$。取独立 $B_{k,n}\sim\operatorname{Beta}(k,M)$（$1\le k\le n$），由定理 157.1 它们作为无序多重集与谱点的模平方同律。记
$$
\mu_n=\frac{n}{n+M},\quad
\sigma_n^2=\frac{nM}{(n+M)^2(n+M+1)},\quad
\delta_n=\frac{M}{(n+M)^2\sigma_n}.
$$
这些是第 159 章的最高形状参数，满足 $\delta_n\asymp n^{-1/2}$，且 $\sqrt n\delta_n\to d_\gamma=\sqrt{\gamma/(1+\gamma)}$。固定 $x\in\mathbb R$，设
$$
t_n(x)=\mu_n+\sigma_n x,\qquad
O_n(x)=\#\{|z_i|^2>t_n(x)\},\qquad
p_{j,n}(x)=\Pr(B_{n-j,n}>t_n(x)),\ 0\le j<n.
\tag{163.1}
$$
对充分大 $n$，$t_n(x)\in(0,1)$，且 $O_n(x)$ 分布为 $n$ 个独立 Bernoulli 变量之和，成功概率 $p_{j,n}(x)$。

**引理 163.1（均匀边缘形状近似）。** 对每个固定 $L>0$，
$$
\sup_{0\le j\le L\sqrt n}|p_{j,n}(x)-\bar\Phi(x+\delta_n j)|\to0.
\tag{163.2}
$$

**证明。** 对 $k=n-j$，其均值 $\mu_{k,n}=k/(k+M)$、标准差 $\sigma_{k,n}=\sqrt{kM}/[(k+M)\sqrt{k+M+1}]$。对 $j\le L\sqrt n$，直接由式子得 $\sigma_{k,n}/\sigma_n=1+O_L(n^{-1/2})$。均值差为
$$
\mu_n-\mu_{k,n}=\frac{Mj}{(n+M)(k+M)}
=\frac{Mj}{(n+M)^2}+O_L(n^{-1}).
$$
故真实标准化门槛 $(t_n(x)-\mu_{k,n})/\sigma_{k,n}=x+\delta_n j+O_{L,x}(n^{-1/2})$。在本窗口 $k,M$ 都与 $n$ 同阶，门槛有界；由第 158 章统一相对尾估计，非负门槛的存活概率一致近于正态存活概率，负门槛也可由相对左尾估计取补得到一致的绝对误差。利用正态分布函数的有界导数即可得 (163.2)。证毕。

## 163.2　远离最高形状的尾和

只在固定 $L\sqrt n$ 个形状上得到每项近似仍不够：总计有 $n$ 项，其中大多数离边缘中心远。下面的简洁二阶界使窗口截断严格可控。

**引理 163.2（远形状尾和）。** 对每个固定 $x$，存在 $C,L_0>0$，使 $L\ge L_0$ 时
$$
\limsup_{n\to\infty}\delta_n\sum_{j>L\sqrt n}p_{j,n}(x)\le C/L.
\tag{163.3}
$$

**证明。** 对所有 $1\le k=n-j\le n$，有
$$
\mu_n-\mu_{k,n}=\frac{Mj}{(n+M)(k+M)}\ge\frac{Mj}{(n+M)^2}\ge c j/n
$$
其中 $c>0$ 只需依赖比值的固定正下界和有限上界。$|\sigma_n x|=O_x(n^{-1/2})$，故若 $j>L\sqrt n$ 且 $L$ 充分大，$t_n(x)-\mu_{k,n}\ge (c/2)j/n>0$。由于 $\operatorname{Var}B_{k,n}=kM/[(k+M)^2(k+M+1)]\le 1/[4(M+1)]\le1/(4n)$，Chebyshev 给 $p_{j,n}(x)\le C'n/j^2$。从 $j>L\sqrt n$ 求和至 $n-1$ 至多 $C''\sqrt n/L$。再用 $\delta_n\asymp n^{-1/2}$ 得 (163.3)。证毕。

即使 $x<0$，只要让 $L$ 适当大，远形状门槛也必为正；这避免了误用只在正门槛上成立的概率尾界。

## 163.3　外侧计数的渐近函数及中心极限

定义两个函数
$$
A(x)=\int_x^\infty\bar\Phi(u)du=\phi(x)-x\bar\Phi(x),\qquad
V(x)=\int_x^\infty\bar\Phi(u)\Phi(u)du.
\tag{163.4}
$$
第一等式由分部积分得到，第二个函数 $V(x)$ 对所有有限 $x$ 严格正且有限，因为其被积函数严格正且被 $\bar\Phi(u)$ 支配。

**定理 163.3（固定边缘偏移的外侧计数）。** 在上述假设下，对每个固定实数 $x$，
$$
\delta_n E O_n(x)\to A(x),\qquad
\delta_n\operatorname{Var}(O_n(x))\to V(x),
\qquad
\sqrt{\delta_n}(O_n(x)-E O_n(x))\Rightarrow N(0,V(x)).
\tag{163.5}
$$

**证明。** 均值、方差分别为 $\sum_jp_{j,n}(x)$ 与 $\sum_j p_{j,n}(x)(1-p_{j,n}(x))$。先限于 $0\le j\le L\sqrt n$。由 (163.2)，将各项替换为 $\bar\Phi(x+\delta_n j)$ 或 $\bar\Phi(x+\delta_n j)\Phi(x+\delta_n j)$ 后，总误差乘 $\delta_n$ 趋零：窗口项数 $O_L(\sqrt n)$，逐项误差一致趋零，且函数 $p(1-p)$ 在 $[0,1]$ 是 Lipschitz 的。对有界窗口，用网格步长 $\delta_n$ 得 Riemann 积分，积分上端 $x+d_\gamma L$。尾部由 (163.3) 一致控制，因 $p(1-p)\le p$。让 $L\to\infty$ 即得两个极限。因 $V(x)>0$ 且 $\delta_n\to0$，方差趋于无穷；每个中心 Bernoulli 项绝对值至多一，除以标准差后满足独立三角阵 Lindeberg 条件。中心极限定理再乘标准差与 $1/\sqrt{\delta_n}$ 的比，即给最后一式。证毕。

特别地 $A(0)=1/\sqrt{2\pi}$，$V(0)=1/(2\sqrt\pi)$。第二个常数的证明可用独立标准正态 $U,W$：由 Tonelli，
$$
\int_{\mathbb R}\bar\Phi(t)\Phi(t)dt=E(W-U)_+=1/\sqrt\pi.
$$
被积函数为偶函数，故在非负半轴积分等于一半。因此宏观圆周之外的平均点数及方差分别为
$$
E O_n(0)\sim\sqrt{\frac{(1+\gamma)n}{2\pi\gamma}},\qquad
\operatorname{Var}O_n(0)\sim\frac1{2\sqrt\pi}\sqrt{\frac{(1+\gamma)n}{\gamma}}.
\tag{163.6}
$$
标准差为 $n^{1/4}$ 阶，不是极值位置的 Gumbel 波动，也不是一个固定均值 Poisson 计数。中心极限定理使用实际均值；(163.6) 的等价主项本身未提供精度足够的替换中心。

## 163.4　临界环带的联合波动

固定 $x<y$，计数 $O_n(x)-O_n(y)$ 表示两阈值之间的环带点数，且 $O_n(y)\le O_n(x)$。同一半径的两次超阈事件是嵌套的，所以
$$
\operatorname{Cov}(O_n(x),O_n(y))=\sum_{j=0}^{n-1} p_{j,n}(y)(1-p_{j,n}(x)).
$$
因此和定理 163.3 相同的有限窗口与远尾控制给出
$$
\delta_n\operatorname{Cov}(O_n(x),O_n(y))\to
C(x,y)=\int_0^\infty \bar\Phi(y+u)\Phi(x+u)du.
\tag{163.7}
$$
对于任意有限个实偏移 $x_1,\ldots,x_l$，中心化计数乘 $\sqrt{\delta_n}$ 联合收敛到中心 Gaussian 向量，协方差矩阵元素为对称化公式 $C(\min(x_i,x_j),\max(x_i,x_j))$。确实，对任意固定实系数向量 $a$，同一独立 Beta 半径贡献的线性组合的中心化值有界于 $2\sum_i|a_i|$；不同半径仍独立。若归一化后的方差极限 $a^*Ca>0$，Lindeberg 给一维中心极限；若为零，Chebyshev 给依概率趋零。Cramér–Wold 法给联合高斯极限（允许退化）。这也包含任意固定临界环带的中心波动。

最后，极值阈值 $x=a_n+x'/a_n$ 会随 $n$ 发散，而上述定理对每个固定 $x$ 使用 (163.3)。所以不能直接把 (163.5) 的 $A,V$ 代入随 $n$ 变化的极值阈值来推出 Gumbel；第 159 章的相对中偏差与尾和论证恰为此多提供了必要控制。

## 习题

[查看本章题解](SOLUTIONS.md#第一百六十三章)

<div data-mb-exercise="ch163-ex01">

**习题 163.1。** 设 $M=n$，写出宏观圆周外平均点数及方差的首项。求方差与均值的极限比值，并说明与泊松方差的区别。

</div>

<div data-mb-exercise="ch163-ex02">

**习题 163.2。** 设 $x=1$、$\gamma=3$，用 $A$ 的显式公式计算 $EO_n(1)/\sqrt n$ 的极限（可保留 $\phi,\Phi$ 或给近似数值）。

</div>

<div data-mb-exercise="ch163-ex03">

**习题 163.3。** 证明 $A'(x)=-\bar\Phi(x)$，并由 (163.5) 确定 $x<y$ 的临界环带点数期望乘 $\delta_n$ 的极限，再写成单积分。

</div>

<div data-mb-exercise="ch163-ex04">

**习题 163.4。** 对 $x<y$，从独立 Beta 变量得到临界环带点数的方差，直接由 Riemann 和与远形状估计求其归一化极限，并核对 (163.7) 的协方差表达式。

</div>

<div data-mb-exercise="ch163-ex05">

**习题 163.5。** 令 $M=n$，说明将定理 163.3 的中心 $EO_n(0)$ 换成由 (163.6) 得到的 $\sqrt{n/\pi}$ 需要什么额外误差估计。为什么仅有均值等价式无法保证替换？

</div>
