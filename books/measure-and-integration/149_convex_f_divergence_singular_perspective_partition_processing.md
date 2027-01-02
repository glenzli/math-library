# 第一百四十九章　凸函数散度的奇异部分、有限分割与数据处理不等式

前章在条件分拆中计算了相对熵和不同块的互信息。相对熵、全变差及 Hellinger 距离均描述概率分布之间的差异：全变差保留了最大事件偏差，Hellinger 距离对平方根密度更敏感，上述散度可由凸生成函数统一描述。要让这种构造适用于一般测度而非仅正密度的有限概率表，必须包含相对另一测度的奇异部分，并证明有限分割可以恢复完整散度。本章通过齐次透视函数定义一般凸函数散度并证明其有限分割恢复定理。

## 149.1 凸生成函数与齐次透视函数

设 $f:[0,\infty)\to[0,\infty]$ 为下半连续凸函数，在 $(0,\infty)$ 有限且 $f(1)=0$。对于满足同样下半连续性和内部有限性、不一定非负的凸函数，若在1归零，可以减去1处的一条支撑线 $c(s-1)$ 得到这样的非负生成函数，而不改变概率散度（证明见下文）。记无穷远处的斜率

$$
f_\infty=\lim_{s\to\infty}f(s)/s\in[0,+\infty].
$$

极限存在，因为 $s>1$ 时割线斜率 $(f(s)-f(1))/(s-1)$ 非减、非负，并且 $f(s)/s$ 与其具有相同极限。定义非负坐标上的齐次透视函数

$$
\Phi_f(p,q)=
\begin{cases}
q f(p/q),&q>0,\\
p f_\infty,&q=0,\ p>0,\\
0,&q=p=0.
\end{cases}
$$

其中 $q>0,p=0$ 的公式使用可能无穷的 $f(0)$。该定义对同时缩放两坐标满足非负齐次性 $\Phi_f(\lambda p,\lambda q)=\lambda\Phi_f(p,q)$（$\lambda>0$，零尺度单独取0）。

对同一可测空间的概率 $P,Q$，取有限共同支配测度 $\lambda=P+Q$，密度 $p=dP/d\lambda,q=dQ/d\lambda$，定义

$$
\boxed{D_f(P\Vert Q)=\int\Phi_f(p,q)\,d\lambda.}
$$

非负被积函数允许正无穷值。若换成任何另一有限共同支配测度 $\nu$，记 $\widetilde p=dP/d\nu,\widetilde q=dQ/d\nu$，则 $d\lambda/d\nu=\widetilde p+\widetilde q$。在其正值集合上有 $p=\widetilde p/(\widetilde p+\widetilde q),q=\widetilde q/(\widetilde p+\widetilde q)$，由齐次性与换测度得到同一积分；在两密度同为0处 $\Phi_f=0$。所以定义与支配测度选择无关。

若 $P=rQ+P^\perp$ 是相对于 $Q$ 的 Lebesgue 分解，取 $Q$ 与奇异部分互不相交的可测承载集。可分别在绝对连续和奇异区域使用各自的支配测度，得到

$$
\boxed{D_f(P\Vert Q)=\int f(r)dQ+f_\infty P^\perp(X),}
$$

约定奇异质量为0时最后项为0，即使 $f_\infty=\infty$。若原生成函数减去 $c(s-1)$，齐次透视在所有情形相应减去 $c(p-q)$（无穷值减有限量仍为无穷）；积分为 $c(P(X)-Q(X))=0$，故概率散度不变。

## 149.2 典型散度及其奇异边界

全变差对应于 $f(s)=|s-1|/2$。这时 $\Phi_f(p,q)=|p-q|/2$ 在奇异边界上亦成立，所以 $D_f(P\Vert Q)=d_{\rm TV}(P,Q)$。

Hellinger 平方距离在采用 $H^2(P,Q)=\tfrac12\int(\sqrt p-\sqrt q)^2d\lambda$ 的归一化约定下，对应于 $f(s)=(\sqrt s-1)^2/2$，$f_\infty=1/2$。相对熵使用 $f(s)=s\log s-s+1$（$0\log0=0$），其 $f(0)=1,f_\infty=+\infty$。若 $P\ll Q$，归一化的线性项积分为0，故 $D_f(P\Vert Q)=\int r\log r\,dQ$；若 $P$ 含正奇异质量，则散度为无穷。

特别若 $P\perp Q$，绝对连续密度为0、奇异质量为1，统一公式给 $D_f=f(0)+f_\infty$。因此互相奇异时全变差和上述规范 Hellinger 平方皆为1，而相对熵为无穷。不能仅在 $q>0$ 的区域积分 $qf(p/q)$ 而漏掉后一部分。

## 149.3 可数支撑线表示与联合凸性

对每个正有理数 $r$，选 $f$ 在 $r$ 处的一条有限斜率支撑线 $\ell_r(s)=a_r s+b_r$。再加入恒零支撑线。因为凸函数在开正半轴上连续且其局部支撑斜率有界，取有理数趋于任意 $s>0$，有 $\ell_r(s)\to f(s)$，故 $f(s)$ 是这些可数支撑线的上确界。

端点同样成立。若 $f(0)<\infty$，下半连续凸性给 $\lim_{r\downarrow0}f(r)=f(0)$，而任取固定 $R>0$，有 $a_r\le(f(R)-f(r))/(R-r)$ 对 $r<R$，故 $\liminf_{r\downarrow0}\ell_r(0)\ge f(0)$；若 $f(0)=+\infty$，下半连续性使 $f(r)\to\infty$，上述割线斜率最终为负，仍有 $\ell_r(0)=f(r)-r a_r\to\infty$。此外任意支撑斜率至多 $f_\infty$（用支撑线与 $f(s)$ 比较并让 $s\to\infty$），而对 $r>1$，$a_r\ge f(r)/(r-1)$，故斜率上确界恰为 $f_\infty$。

于是对全部 $p,q\ge0$，统一有

$$
\boxed{\Phi_f(p,q)=\sup_{j\ge0}(a_jp+b_jq),}
$$

其中编号0为零线，其他编号枚举正有理数支撑线。$q>0$ 时这是生成函数的支撑线表示，$q=0,p>0$ 时由斜率上确界验证，原点显然为0。由此 $\Phi_f$ 下半连续且联合凸（仿射函数上确界）。取共同的支配测度并应用逐点凸性，得到 $D_f$ 对 $(P,Q)$ 联合凸：任意有限凸混合的散度至多其各项散度的对应凸组合。

## 149.4 有限可测分割的散度恢复定理

设 $\mathcal A=\{A_1,\ldots,A_m\}$ 为有限可测分割，记

$$
D_f^{\mathcal A}(P\Vert Q)=\sum_{i=1}^m\Phi_f(P(A_i),Q(A_i)).
$$

对每个分割块，由支撑线表示，

$$
\Phi_f(P(A_i),Q(A_i))
=\sup_j\int_{A_i}(a_jp+b_jq)d\lambda
\le\int_{A_i}\Phi_f(p,q)d\lambda.
$$

故分割散度不超过原散度，细化分割也不会降低它（在每个旧分割块用同一支撑线比较）。

为反向证明，令 $\Phi_N(p,q)=\max_{0\le j\le N}(a_jp+b_jq)$。这些非负函数单调趋向 $\Phi_f$。选取由最先达到最大值的线编号定义的有限可测分割 $\mathcal A_N$，则在其第 $j$ 块上 $\Phi_N(p,q)=a_jp+b_jq$。因此

$$
\int\Phi_N(p,q)d\lambda
=\sum_{A_j\in\mathcal A_N}[a_jP(A_j)+b_jQ(A_j)]
\le D_f^{\mathcal A_N}(P\Vert Q).
$$

由单调收敛，包括无穷散度在内，得到

$$
\boxed{D_f(P\Vert Q)=\sup_{\mathcal A\ \text{有限可测分割}}D_f^{\mathcal A}(P\Vert Q).}
$$

该结论不要求可测空间的 σ-代数可数生成，也不依赖测度正则性：有限分割由密度函数与支撑线直接构造。

## 149.5 可测映射与 Markov 核的数据处理不等式

若 $T:X\to Y$ 可测，则 $Y$ 的任意有限分割拉回为 $X$ 的有限分割，概率质量相同。由上节的上确界公式，

$$
D_f(T_*P\Vert T_*Q)\le D_f(P\Vert Q).
$$

这个不等式还适用于随机处理。设 $K:X\times\mathcal B_Y\to[0,1]$ 是 Markov 核（对每个 $x$ 固定为一个概率测度，对每个输出可测集，其概率关于 $x$ 可测），$PK,QK$ 为输出边缘。令 $\lambda=P+Q$，在乘积空间上定义 $\lambda(dx)K(x,dy)$，即对积可测集合 $E$ 赋值 $\int_X K(x,E_x)d\lambda(x)$。这里 $E_x$ 逐个可测（第9章），而使 $x\mapsto K(x,E_x)$ 可测的积可测集合构成一个 Dynkin 类：它包含全集，对补集封闭，并对不交可列并封闭（核的可数可加性使相应函数相加）。它包含可测矩形，故由第7章的 $\pi$–$\lambda$ 定理包含全部积可测集合。再由单调收敛，这个赋值对不交可列并可加，总质量为 $\lambda(X)=2$，所以确是有限测度。输入联合分布 $P(dx)K(x,dy)$ 和 $Q(dx)K(x,dy)$ 相对于共同支配测度的密度分别仍为 $p(x),q(x)$（先检验矩形再推广到乘积可测函数）。因此联合散度恰等于原散度：对透视函数积分，内层 $K(x,Y)=1$。最后对输出坐标投影应用确定性数据处理，得到

$$
\boxed{D_f(PK\Vert QK)\le D_f(P\Vert Q).}
$$

这条证明不需要预先构造逆条件核，也允许两个输入概率有奇异部分。下一章在绝对连续和严格凸条件下进一步研究何时数据处理取等、怎样恢复丢失的部分。

## 149.6 习题

<div data-mb-exercise="ch149-ex01">

证明齐次透视定义与共同支配测度选择无关，推出 Lebesgue 分解公式和减去支撑线不改变概率散度的性质。

</div>

<div data-mb-exercise="ch149-ex02">

分别利用全变差、Hellinger 平方和相对熵的凸生成函数计算 $f(0),f_\infty$ 与互相奇异概率的散度，说明只积分绝对连续部分为何不够。

</div>

<div data-mb-exercise="ch149-ex03">

证明可数支撑线表示在内部、零端点及无穷斜率处均成立，进而证明 $\Phi_f$ 和 $D_f$ 的联合凸性。

</div>

<div data-mb-exercise="ch149-ex04">

证明有限分割散度的细化单调性及上确界恢复定理，明确如何构造达到逐步下逼近的有限分割。

</div>

<div data-mb-exercise="ch149-ex05">

从有限分割恢复定理证明可测映射的数据处理，再利用共同 Markov 核的联合分布推广到随机处理。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十九章)
