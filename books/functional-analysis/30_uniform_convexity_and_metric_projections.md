# 第三十章　一致凸性怎样把最近点逼出来

有限维逼近可能使到逼近约束集的最小距离收敛，但这本身未必足以控制极小点的位置误差。一致凸性通过凸性模量建立距离误差与极小点位置误差之间的联系。本章据此证明闭凸集上的度量投影存在唯一性，并研究目标点及约束集扰动下的定量稳定性。

## 30.1　记录可以用于误差估计的中点亏量

设 $X$ 是实或复 Banach 空间。对 $0<\epsilon\le2$，定义
$$
\delta_X(\epsilon)=
\inf_{\substack{\|u\|,\|v\|\le1\\ \|u-v\|\ge\epsilon}}
\left(1-\left\|\frac{u+v}{2}\right\|\right),
\qquad \delta_X(0)=0 .
\tag{30.1}
$$
若 $\delta_X(\epsilon)>0$ 对所有 $0<\epsilon\le2$ 成立，称 $X$ 一致凸。在零空间中，上述下确界取空集约定 $+\infty$；后面的距离结论在零空间中直接成立。Hilbert 空间由平行四边形恒等式有 $\delta_X(\epsilon)\ge1-\sqrt{1-\epsilon^2/4}$。对 $L^p$（$2\le p<\infty$）可用 Clarkson 中点不等式
$$
\left\|\frac{u+v}{2}\right\|_p^p+
\left\|\frac{u-v}{2}\right\|_p^p
\le\frac{\|u\|_p^p+\|v\|_p^p}{2},
\tag{30.2}
$$

为验证它，对每对标量 $a,b$，令 $s=|(a+b)/2|^2$、$t=|(a-b)/2|^2$。由 $p/2\ge1$、平行四边形恒等式及凸性，
$$
s^{p/2}+t^{p/2}\le(s+t)^{p/2}
=\left(\frac{|a|^2+|b|^2}{2}\right)^{p/2}
\le\frac{|a|^p+|b|^p}{2}.
$$
逐点积分得到 (30.2)，因而 $\delta_{L^p}(\epsilon)\ge1-(1-(\epsilon/2)^p)^{1/p}$。$1<p<2$ 的不同幂次见《非线性泛函分析》第十四章。

**引理 30.1（同一半径下的中点约束）。** 设 $C$ 非空闭凸，$x\in X$，记 $d=\operatorname{dist}(x,C)$。若 $c_1,c_2\in C$，且 $\|x-c_i\|\le R$、$R>0$，则
$$
\delta_X\!\left(\frac{\|c_1-c_2\|}{R}\right)\le 1-\frac{d}{R}.
\tag{30.3}
$$
若 $X$ 一致凸，则存在唯一最近点 $P_Cx$，任何极小化序列均依范数收敛至该点。

**证明。** 对 $u=(x-c_1)/R$、$v=(x-c_2)/R$ 应用凸性模量的定义，而 $\|(u+v)/2\|\ge d/R$，因为 $(c_1+c_2)/2\in C$。若 $d=0$，极小化序列直接趋于 $x\in C$。若 $d>0$ 而某极小化序列不是 Cauchy，则可在任意充分靠后的序列下标中找到彼此相隔至少 $\gamma>0$ 的两项。适当减小 $\gamma$ 使 $\gamma\le d$。令 $R=d+s$ 且 $0<s\le d$，充分靠后的两项都满足这个半径界；式（30.3）的左边至少是 $\delta_X(\gamma/(2d))>0$，而右边 $s/(d+s)$ 可任意小，矛盾。由空间完备及集合闭性得到最近点；若有两个不同最近点，交替取二者会得到不是 Cauchy 的极小化序列。因此最近点唯一。

## 30.2　目标点移了一点，投影点至多移多少

**定理 30.2（同一可行集上的目标扰动）。** 在一致凸空间中，设 $C$ 非空闭凸，令 $p=P_Cx$、$q=P_Cy$、$h=\|x-y\|$、$d=\operatorname{dist}(x,C)$。若 $R=d+2h>0$，则
$$
\delta_X(\|p-q\|/R)\le 2h/R.
\tag{30.4}
$$
若 $\delta_X(\epsilon)\ge c\epsilon^s$ 对 $0\le\epsilon\le2$ 成立，$c>0$、$s\ge1$，则
$$
\|p-q\|\le (2h/c)^{1/s} R^{1-1/s}.
\tag{30.5}
$$
特别地，度量投影在范数下连续；在有界目标区域上给出一致的局部 Hölder 界。在 $L^p$（$2\le p<\infty$）中还有
$$
\|p-q\|_p\le 2^{1-1/p}\big((d+2h)^p-d^p\big)^{1/p}.
\tag{30.6}
$$

**证明。** 距离函数由三角不等式满足 $|d(x,C)-d(y,C)|\le h$。于是 $\|x-q\|\le h+d(y,C)\le d+2h$，且 $\|x-p\|=d$。对这两个点应用式（30.3）得到（30.4），代入模量的幂下界即得（30.5）。若 $R=0$，则 $x=y\in C$，无需估计。对一般模量，固定 $x$ 并令 $h\to0$：若 $d>0$ 而 $\|p-q\|$ 不趋零，左端具有共同的严格正下界，而右端趋于零；若 $d=0$，直接有 $\|p-q\|\le2h$。这也独立给出连续性。在有界目标区域，选任一 $c_0\in C$，用 $d(x,C)\le\|x-c_0\|$ 可获得 $R$ 的一致上界。对 $L^p$，把式（30.2）作用于 $x-p,x-q$，中点范数不小于 $d$，而两边残差范数分别等于 $d$ 和不超过 $d+2h$，整理即得式（30.6）。

在有界目标区域上，由幂型模量下界得到的 (30.5) 给出 $1/s$ 阶 Hölder 估计；一般一致凸性虽保证上述连续性，却未必给出幂型模量下界，因此不能仅由一致凸性宣称此幂次估计。Hilbert 空间可利用内积最优性得到更强的非扩张性；这里的估计不依赖内积，可用于非 Hilbert 的 $L^p$ 和其他一致凸空间。

## 30.3　扰动约束集以及有限维逼近

对于两个非空闭凸集，记 Hausdorff 距离
$$
d_H(C,D)=\max\left\{\sup_{c\in C}\operatorname{dist}(c,D),\space
                        \sup_{v\in D}\operatorname{dist}(v,C)\right\}.
$$
两集都不必有界，以下扰动估计要求 Hausdorff 距离为有限值。

**推论 30.3（可行集扰动）。** 在一致凸空间中，设 $C,D$ 都非空闭凸且 $d_H(C,D)\le h$，$p=P_Cx$、$q=P_Dx$，$d=\operatorname{dist}(x,C)$，$R=d+2h>0$。存在 $q'\in C$，使 $\|q'-q\|\le h$，且
$$
\delta_X(\|p-q'\|/R)\le 2h/R.
$$
若有定理 30.2 的幂模量下界，便得
$$
\|P_Cx-P_Dx\|\le h+(2h/c)^{1/s}(d+2h)^{1-1/s}.
\tag{30.7}
$$

**证明。** 取 $q'=P_Cq$，由 Hausdorff 距离的估计得 $\|q-q'\|\le h$。又 $P_Dp$ 与 $p$ 的距离不超过 $h$，故 $\|x-q\|\le\|x-P_Dp\|\le d+h$。于是 $\|x-q'\|\le d+2h$，应用引理 30.1 再用三角不等式即可。若 $R=0$，两集相同且 $x$ 在其中，结论也成立。

还有一种实际情形不应使用全局 Hausdorff 距离：若 $C$ 非空闭凸，且其非空闭凸子集 $C_N$ 递增、并集在 $C$ 中稠密（例如有限维逼近空间），则 $\operatorname{dist}(x,C_N)$ 递减到 $\operatorname{dist}(x,C)$，但 $d_H(C_N,C)$ 完全可能一直是无穷大。此时直接把 $p_N=P_{C_N}x$ 当成 $C$ 中极小化序列，便得 $p_N\to p=P_Cx$。距离值收敛可这样看：给定 $\epsilon>0$，在并集中取距 $p$ 不超过 $\epsilon$ 的点，它从某个 $N$ 起一直可行，故 $\lim_N\operatorname{dist}(x,C_N)\le d+\epsilon$；反向不等式由 $C_N\subset C$。若 $X=L^p$、$2\le p<\infty$，同样的中点计算给更精确的证书
$$
\|p_N-p\|_p\le 2^{1-1/p}\big(d(x,C_N)^p-d(x,C)^p\big)^{1/p}.
\tag{30.8}
$$
上述估计仅依赖逼近约束集与原约束集的极小距离之差，并不要求约束集之间具有有限 Hausdorff 距离。

## 习题

[本章习题解答](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 从 (30.2) 推出 $\delta_{L^p}(\epsilon)\ge \epsilon^p/(p2^p)$，其中 $2\le p<\infty$。若 $d(x,C)+2\|x-y\|\le R_0$，分别用 (30.5) 和 (30.6) 给出投影的 $1/p$ 次 Hölder 常数上界。比较两者。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 在 $\ell^4_2$ 令 $C=\{(t,0):t\in\mathbb R\}$、$D=\{(t,b):t\in\mathbb R\}$，$b>0$。计算 Hausdorff 距离与任意 $x$ 的两次投影位置差。再证一致凸空间中任意非空闭凸集的平移 $D=C+v$ 满足 $d_H(C,D)\le\|v\|$，及 $P_Dx=P_C(x-v)+v$。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 在 $\ell^p$（$2\le p<\infty$）中取 $C=\{x:x_1=0\}$，对正整数 $N$ 令 $C_N=\{x:x_1=0,\ x_j=0\ (j>N)\}$。算出 $d(x,C_N)^p-d(x,C)^p$ 及两个投影的差，与式（30.8）比较。同时说明 $d_H(C_N,C)$ 为何无穷大。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 在实 $L^4$ 中，设 $C$ 非空闭凸，已知某个近似可行点距 $C$ 至多 $\eta$，且它到 $x$ 的距离至多 $d(x,C)+\epsilon$。求它到 $P_Cx$ 的一个显式位置误差上界。允许先把该点投到 $C$。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 对实 $L^p$、$2\le p<\infty$，取 $C=\{f:f\ge0\text{ 几乎处处}\}$。求度量投影并证明这个特殊的投影非扩张。说明该非扩张性与一般 Hölder 估计之间的区别。

</div>
